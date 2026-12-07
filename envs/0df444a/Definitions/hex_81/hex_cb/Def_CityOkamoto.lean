-- Prove2me | Definitions.hex_81.hex_cb.Def_CityOkamoto
-- name    : CityOkamoto
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:24:27.183889+00:00
-- url     : https://prove2.me/theorems/81cbdde9-d58b-5e8a-b689-770f9e423329
-- title:
--   Okamoto identification under active attack
-- statement:
--   Okamoto identification under active attack, over $G=\langle g\rangle$ of order $p$ with second generator $g_2$ (conventions of `CryptologyCity_DLogIdentification`).
--
--   - Key $(x_1,x_2)$, public key $X=g^{x_1}g_2^{x_2}$; the prover sends $A=g^{r_1}g_2^{r_2}$, receives $e$ and answers $z_i=r_i+ex_i$.
--   - `okamotoHonestTranscript`, `okamotoSimTranscript`: the honest law of $(A,e,z_1,z_2)$ with $e\leftarrow C$, and the simulator $z_1,z_2\leftarrow\mathbb Z_p$, $A=g^{z_1}g_2^{z_2}X^{-e}$.
--   - `OkamotoActiveImpersonator`: initialises on $(g_2,X)$, plays $n$ sequential sessions as a verifier (adaptive challenges, receives responses), then commits, receives a challenge and responds.
--   - `okaSession`, `okaSessions`, `okaView`: the active phase against the honest prover holding $(x_1,x_2)$.
--   - `okaActiveGame`: $w,x_1,x_2\leftarrow\mathbb Z_p$, $g_2=g^w$, active phase, then impersonation against $e\leftarrow C$; win iff `okamotoAccepts`.
--   - `okaRewind`: commit once, answer two independent challenges from the same state; return the extracted $((z_1-z_1')(e-e')^{-1},(z_2-z_2')(e-e')^{-1})$ if both accept with $e\ne e'$.
--   - `okaRed`: the DLOG adversary that on $W$ uses $g_2=W$, samples its own key, runs the active phase honestly, rewinds, and outputs $(x_1-y_1)(y_2-x_2)^{-1}$ when the extracted $y_2\ne x_2$.
--   - `okaForkGame`: the event that the rewinding in `okaRed` succeeds, on a uniform instance.
-- source:
--   Okamoto, CRYPTO 1992; https://cryptology.city/Reductions/prime-order-dlog-to-okamoto-identification-protocol-oka92

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification

/-!
# Okamoto identification under active attack (Okamoto 1992)

Built on `Definitions.Def_CryptologyCity_DLogIdentification` and its conventions: one fixed
group `G` with generator `g` of order `p`, exponents in `ZMod p`, `g^x` is `g ^ x.val`,
adversaries are arbitrary `PMF`-valued functions, and the verifier's challenge is uniform on a
nonempty finite set `C ⊆ ℤ_p`.

The Okamoto protocol uses a second generator `g₂`. The secret key is `(x₁, x₂)`, the public key
is `X = g^{x₁} g₂^{x₂}`. The prover sends `A = g^{r₁} g₂^{r₂}`, receives `e`, and answers
`(z₁, z₂) = (r₁ + e x₁, r₂ + e x₂)`; the verifier checks `okamotoAccepts g g₂ X A e z₁ z₂`.

* `okamotoHonestTranscript` / `okamotoSimTranscript`: the honest transcript law and the
  honest-verifier simulator.
* `OkamotoActiveImpersonator`: an impersonator that first plays `n` sequential sessions as a
  (possibly cheating) verifier against the honest prover, then plays the prover.
* `okaActiveGame` / `okaActiveAdv`: impersonation under active attack, with `g₂ = g^w` for
  uniform `w`.
* `okaRed`: the fixed reduction to DLOG. On `W` it uses `g₂ = W`, samples its own key
  `(x₁, x₂)`, runs the active phase honestly, rewinds the impersonation phase on two
  independent challenges, extracts a second witness `(y₁, y₂)` and outputs
  `(x₁ - y₁)(y₂ - x₂)⁻¹` when `y₂ ≠ x₂`.
* `okaForkGame`: the event that `okaRed`'s rewinding yields two accepting transcripts with
  distinct challenges.
-/

open scoped ENNReal

namespace CityOkamoto

open CryptologyCity

variable {G : Type*} [Group G]

/-- An Okamoto transcript `(A, e, z₁, z₂)`. -/
abbrev OkamotoTranscript (G : Type*) (p : ℕ) := G × ZMod p × ZMod p × ZMod p

/-- The law of an honest Okamoto transcript for generators `g, g₂` and secret key `(x₁, x₂)`:
`r₁, r₂ ← ℤ_p`, `A = g^{r₁} g₂^{r₂}`, `e ← C`, `z_i = r_i + e x_i`. -/
noncomputable def okamotoHonestTranscript (g g₂ : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (x₁ x₂ : ZMod p) : PMF (OkamotoTranscript G p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
    (PMF.uniformOfFintype (ZMod p)).bind fun r₂ =>
      (PMF.uniformOfFinset C hC).bind fun e =>
        PMF.pure (g ^ r₁.val * g₂ ^ r₂.val, e, r₁ + e * x₁, r₂ + e * x₂)

/-- The honest-verifier simulator for public key `X`: `z₁, z₂ ← ℤ_p`, `e ← C`,
`A = g^{z₁} g₂^{z₂} (X^e)⁻¹`. -/
noncomputable def okamotoSimTranscript (g g₂ : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (X : G) : PMF (OkamotoTranscript G p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun z₁ =>
    (PMF.uniformOfFintype (ZMod p)).bind fun z₂ =>
      (PMF.uniformOfFinset C hC).bind fun e =>
        PMF.pure (g ^ z₁.val * g₂ ^ z₂.val * (X ^ e.val)⁻¹, e, z₁, z₂)

/-- An impersonator against the Okamoto protocol under active attack, with state type `St`.
On the parameters `(g₂, X)` it initialises its state; it then plays `n` sequential sessions
as a verifier against the honest prover (on each prover commitment `A` it chooses a
challenge, then receives the prover's response); finally it plays the prover: it outputs a
commitment, receives the challenge and outputs a response. -/
structure OkamotoActiveImpersonator (G : Type*) (p : ℕ) (St : Type*) where
  /-- The number of sessions with the honest prover. -/
  n : ℕ
  /-- Initial state on the second generator `g₂` and the public key `X`. -/
  init : G → G → PMF St
  /-- Cheating verifier: on the prover's commitment, choose a challenge and update the state. -/
  challenge : St → G → PMF (ZMod p × St)
  /-- Cheating verifier: receive the prover's response. -/
  receive : St → ZMod p × ZMod p → PMF St
  /-- Impersonation, commit phase. -/
  commit : St → PMF (G × St)
  /-- Impersonation, response phase. -/
  respond : St → ZMod p → PMF (ZMod p × ZMod p)

variable {p : ℕ} {St : Type*}

/-- One session of the honest prover with witness `(x₁, x₂)` against the impersonator in
state `st`: `r₁, r₂ ← ℤ_p`, the impersonator picks `e` on `A = g^{r₁} g₂^{r₂}`, and receives
`(r₁ + e x₁, r₂ + e x₂)`. -/
noncomputable def okaSession (g g₂ : G) [NeZero p] (x₁ x₂ : ZMod p)
    (A : OkamotoActiveImpersonator G p St) (st : St) : PMF St :=
  (PMF.uniformOfFintype (ZMod p)).bind fun r₁ =>
    (PMF.uniformOfFintype (ZMod p)).bind fun r₂ =>
      (A.challenge st (g ^ r₁.val * g₂ ^ r₂.val)).bind fun eSt =>
        A.receive eSt.2 (r₁ + eSt.1 * x₁, r₂ + eSt.1 * x₂)

/-- `k` sequential sessions of the honest prover with witness `(x₁, x₂)`. -/
noncomputable def okaSessions (g g₂ : G) [NeZero p] (x₁ x₂ : ZMod p)
    (A : OkamotoActiveImpersonator G p St) : ℕ → St → PMF St
  | 0, st => PMF.pure st
  | k + 1, st => (okaSessions g g₂ x₁ x₂ A k st).bind (okaSession g g₂ x₁ x₂ A)

/-- The impersonator's state after the active phase: initialise on `(g₂, X)` with
`X = g^{x₁} g₂^{x₂}`, then run `A.n` sessions with the honest prover holding `(x₁, x₂)`. -/
noncomputable def okaView (g g₂ : G) [NeZero p] (x₁ x₂ : ZMod p)
    (A : OkamotoActiveImpersonator G p St) : PMF St :=
  (A.init g₂ (g ^ x₁.val * g₂ ^ x₂.val)).bind (okaSessions g g₂ x₁ x₂ A A.n)

/-- $\mathrm{Game}^{\mathrm{imp\text{-}aa}}$ for Okamoto: `w, x₁, x₂ ← ℤ_p`, `g₂ = g^w`,
`X = g^{x₁} g₂^{x₂}`; active phase; then the impersonator commits to `A'`, receives `e ← C`,
answers `(z₁, z₂)`, and wins iff `okamotoAccepts g g₂ X A' e z₁ z₂`. -/
noncomputable def okaActiveGame [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun w =>
    (PMF.uniformOfFintype (ZMod p)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₂ =>
        (okaView g (g ^ w.val) x₁ x₂ A).bind fun st =>
          (A.commit st).bind fun aSt =>
            (PMF.uniformOfFinset C hC).bind fun e =>
              (A.respond aSt.2 e).bind fun z =>
                PMF.pure (okamotoAccepts g (g ^ w.val) (g ^ x₁.val * (g ^ w.val) ^ x₂.val)
                  aSt.1 e z.1 z.2)

/-- $\mathrm{Adv}^{\mathrm{imp\text{-}aa}}_{\mathcal A} :=
\Pr[\mathrm{Game}^{\mathrm{imp\text{-}aa}}_{\mathcal A} = 1]$. -/
noncomputable def okaActiveAdv [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) : ℝ≥0∞ :=
  okaActiveGame g p C hC A true

/-- Rewinding of the impersonation phase from the post-active-phase state `st`, for
generators `g, W` and public key `X`: commit, draw `e, e' ← C` independently, respond to
each from the same state. Returns `some ((z₁ - z₁')(e - e')⁻¹, (z₂ - z₂')(e - e')⁻¹)` if both
transcripts are accepted and `e ≠ e'`, and `none` otherwise. -/
noncomputable def okaRewind [DecidableEq G] (g W X : G) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) (st : St) :
    PMF (Option (ZMod p × ZMod p)) :=
  (A.commit st).bind fun aSt =>
    (PMF.uniformOfFinset C hC).bind fun e =>
      (PMF.uniformOfFinset C hC).bind fun e' =>
        (A.respond aSt.2 e).bind fun z =>
          (A.respond aSt.2 e').bind fun z' =>
            PMF.pure (if okamotoAccepts g W X aSt.1 e z.1 z.2 ∧
                okamotoAccepts g W X aSt.1 e' z'.1 z'.2 ∧ e ≠ e'
              then some ((z.1 - z'.1) * (e - e')⁻¹, (z.2 - z'.2) * (e - e')⁻¹) else none)

/-- The reduction from an active Okamoto impersonator to DLOG. On `W`: sample
`x₁, x₂ ← ℤ_p`, set `X = g^{x₁} W^{x₂}`, run the active phase with `g₂ = W` and the honest
prover holding `(x₁, x₂)`, rewind the impersonation phase (`okaRewind`), and, if it returns
`(y₁, y₂)` with `y₂ ≠ x₂`, output `(x₁ - y₁)(y₂ - x₂)⁻¹`; otherwise output `0`. -/
noncomputable def okaRed [DecidableEq G] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) : DLogAdversary G p := fun W =>
  (PMF.uniformOfFintype (ZMod p)).bind fun x₁ =>
    (PMF.uniformOfFintype (ZMod p)).bind fun x₂ =>
      (okaView g W x₁ x₂ A).bind fun st =>
        (okaRewind g W (g ^ x₁.val * W ^ x₂.val) C hC A st).map fun o =>
          match o with
          | some y => if y.2 ≠ x₂ then (x₁ - y.1) * (y.2 - x₂)⁻¹ else 0
          | none => 0

/-- The forking event of `okaRed` on a uniform DLOG instance: `w, x₁, x₂ ← ℤ_p`,
`g₂ = g^w`, active phase, and the rewinding returns two accepting transcripts with distinct
challenges. -/
noncomputable def okaForkGame [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : OkamotoActiveImpersonator G p St) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun w =>
    (PMF.uniformOfFintype (ZMod p)).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun x₂ =>
        (okaView g (g ^ w.val) x₁ x₂ A).bind fun st =>
          (okaRewind g (g ^ w.val) (g ^ x₁.val * (g ^ w.val) ^ x₂.val) C hC A st).map
            Option.isSome

end CityOkamoto


