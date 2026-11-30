-- Prove2me | Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
-- name    : CryptologyCity_DLogIdentification
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-28T21:44:24.571668+00:00
-- url     : https://prove2.me/theorems/746d45a8-132a-53e3-a4d0-4f80e6e3b8f6
-- title:
--   Cryptology City: Schnorr and Okamoto identification protocols
-- statement:
--   The Schnorr and Okamoto identification protocols over a fixed cyclic group $G = \langle g \rangle$ of order $p$. Conventions follow `CryptologyCity_DLogGames`. $C \subseteq \mathbb Z_p$ is a nonempty challenge set, and $e \leftarrow C$ is uniform on $C$.
--
--   - `schnorrAccepts g h a e z` holds iff $g^z = a\,h^e$.
--   - `schnorrHonestTranscript g p C hC x` is the law of $(g^r, e, r + ex)$ for $r \leftarrow \mathbb Z_p$ and $e \leftarrow C$.
--   - `schnorrSimTranscript g p C hC h` is the law of $(g^z (h^e)^{-1}, e, z)$ for $z \leftarrow \mathbb Z_p$ and $e \leftarrow C$.
--   - `iidPMF μ n` is the law of $n$ independent samples of $\mu$.
--   - A `SchnorrPassiveImpersonator` consists of a number $n$ of observed transcripts, a commit phase (public key, transcripts) $\mapsto$ (commitment $a$, state), and a response phase (state, challenge) $\mapsto$ response $z$.
--   - **Passive game** `schnorrPassiveGame`. $x \leftarrow \mathbb Z_p$, $n$ honest transcripts for $x$, commit on $(g^x, \text{transcripts})$, $e \leftarrow C$, respond. Win iff `schnorrAccepts g (g^x) a e z`. `schnorrPassiveAdv` is the probability of winning.
--   - **Rewinding reduction** `schnorrRewind`. On $X$: $n$ simulated transcripts for $X$, commit, $e, e' \leftarrow C$ independently, two responses $z, z'$ from the same state. Output $(z - z')(e - e')^{-1}$ if both are accepted for $X$ and $e \ne e'$, and $0$ otherwise.
--   - `okamotoAccepts g g₂ X A e z₁ z₂` holds iff $g^{z_1} g_2^{z_2} = A\,X^e$.
-- source:
--   Cryptology City, https://cryptology.city/Primitives/identification-scheme (Impersonation under passive attack; Schnorr identification protocol), https://cryptology.city/Reductions/dlog-to-schnorr-signatures-sch91, https://cryptology.city/Reductions/prime-order-dlog-to-okamoto-identification-protocol-oka92.

import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
import Mathlib.Algebra.Field.ZMod

/-!
# Cryptology City: the Schnorr and Okamoto identification protocols

Three-move protocols over one fixed finite cyclic group `G = ⟨g⟩` of order `p`, following
<https://cryptology.city/Primitives/identification-scheme> and
<https://cryptology.city/Reductions/dlog-to-schnorr-signatures-sch91>,
<https://cryptology.city/Reductions/prime-order-dlog-to-okamoto-identification-protocol-oka92>.
Conventions are those of `Definitions.Def_CryptologyCity_DLogGames`: exponents are in `ZMod p`,
`g^x` is `g ^ x.val`, adversaries are arbitrary `PMF`-valued functions, and games output `true`
when the adversary wins. The challenge space is a nonempty finite set `C ⊆ ℤ_p`, and the
verifier's challenge is uniform on `C`.
-/

open scoped ENNReal

namespace CryptologyCity

variable {G : Type*} [Group G]

/-! ## Schnorr -/

/-- A Schnorr transcript `(a, e, z)`: commitment, challenge, response. -/
abbrev SchnorrTranscript (G : Type*) (p : ℕ) := G × ZMod p × ZMod p

/-- The Schnorr verifier for public key `h` accepts `(a, e, z)` iff `g^z = a · h^e`. -/
def schnorrAccepts [DecidableEq G] (g h : G) {p : ℕ} (a : G) (e z : ZMod p) : Bool :=
  decide (g ^ z.val = a * h ^ e.val)

/-- The law of an honest Schnorr transcript for secret key `x`: `r ← ℤ_p`, `a = g^r`,
`e ← C`, `z = r + e x`. -/
noncomputable def schnorrHonestTranscript (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (x : ZMod p) : PMF (SchnorrTranscript G p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun r =>
    (PMF.uniformOfFinset C hC).bind fun e =>
      PMF.pure (g ^ r.val, e, r + e * x)

/-- The honest-verifier simulator for public key `h`: `z ← ℤ_p`, `e ← C`,
`a = g^z · (h^e)⁻¹`. -/
noncomputable def schnorrSimTranscript (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (h : G) : PMF (SchnorrTranscript G p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun z =>
    (PMF.uniformOfFinset C hC).bind fun e =>
      PMF.pure (g ^ z.val * (h ^ e.val)⁻¹, e, z)

/-- `n` independent samples of `μ`. -/
noncomputable def iidPMF {α : Type*} (μ : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => μ.bind fun a => (iidPMF μ n).bind fun v => PMF.pure (Fin.cons a v)

/-- A passive impersonator against the Schnorr protocol. It sees `n` honest transcripts
(`n` is part of the adversary), and then plays the prover: on the public key and the
transcripts it outputs a commitment `a` with a state of type `St`, and on the challenge `e`
it outputs a response `z`. -/
structure SchnorrPassiveImpersonator (G : Type*) (p : ℕ) (St : Type*) where
  /-- The number of honest transcripts it observes. -/
  n : ℕ
  /-- Commit phase: public key and transcripts to a commitment and a state. -/
  commit : G → (Fin n → SchnorrTranscript G p) → PMF (G × St)
  /-- Response phase: state and challenge to a response. -/
  respond : St → ZMod p → PMF (ZMod p)

/-- $\mathrm{Game}^{\mathrm{imp\text{-}pa}}$ for Schnorr: `x ← ℤ_p`, `h = g^x`; the impersonator
sees `n` independent honest transcripts for `x`, commits to `a`, receives `e ← C`, answers `z`,
and wins iff the verifier accepts `(a, e, z)` for `h`. -/
noncomputable def schnorrPassiveGame [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (iidPMF (schnorrHonestTranscript g p C hC x) A.n).bind fun ts =>
      (A.commit (g ^ x.val) ts).bind fun aSt =>
        (PMF.uniformOfFinset C hC).bind fun e =>
          (A.respond aSt.2 e).bind fun z =>
            PMF.pure (schnorrAccepts g (g ^ x.val) aSt.1 e z)

/-- $\mathrm{Adv}^{\mathrm{imp\text{-}pa}}_{\mathcal A} :=
\Pr[\mathrm{Game}^{\mathrm{imp\text{-}pa}}_{\mathcal A} = 1]$. -/
noncomputable def schnorrPassiveAdv [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    ℝ≥0∞ :=
  schnorrPassiveGame g p C hC A true

/-- The rewinding reduction from a passive Schnorr impersonator to DLOG. On `X`: simulate `n`
transcripts for public key `X`, run the commit phase to get `(a, st)`, draw two independent
challenges `e, e' ← C`, run the response phase on each from the same `st` to get `z, z'`, and
output `(z - z')(e - e')⁻¹` if both transcripts are accepted and `e ≠ e'`, and `0` otherwise. -/
noncomputable def schnorrRewind [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) {St : Type*} (A : SchnorrPassiveImpersonator G p St) :
    DLogAdversary G p := fun X =>
  (iidPMF (schnorrSimTranscript g p C hC X) A.n).bind fun ts =>
    (A.commit X ts).bind fun aSt =>
      (PMF.uniformOfFinset C hC).bind fun e =>
        (PMF.uniformOfFinset C hC).bind fun e' =>
          (A.respond aSt.2 e).bind fun z =>
            (A.respond aSt.2 e').bind fun z' =>
              PMF.pure (if schnorrAccepts g X aSt.1 e z ∧ schnorrAccepts g X aSt.1 e' z' ∧ e ≠ e'
                then (z - z') * (e - e')⁻¹ else 0)

/-! ## Okamoto -/

/-- The Okamoto verifier for generators `g₁ = g`, `g₂` and public key `X` accepts
`(A, e, z₁, z₂)` iff `g₁^{z₁} g₂^{z₂} = A · X^e`. -/
def okamotoAccepts [DecidableEq G] (g g₂ X : G) {p : ℕ} (A : G) (e z₁ z₂ : ZMod p) : Bool :=
  decide (g ^ z₁.val * g₂ ^ z₂.val = A * X ^ e.val)

end CryptologyCity


