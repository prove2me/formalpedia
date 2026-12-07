-- Prove2me | Definitions.hex_cd.hex_b3.Def_CityKW
-- name    : CityKW
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:23:37.147312+00:00
-- url     : https://prove2.me/theorems/cdb3f91a-b1c3-58ea-8074-4af3a2d2372d
-- title:
--   Chaum–Pedersen proofs and Katz–Wang signatures in the ROM
-- statement:
--   Chaum–Pedersen proofs of equality of discrete logarithms and Katz–Wang signatures in the random-oracle model, over a fixed group $G=\langle g\rangle$ of order $p$ (conventions of `CryptologyCity_DLogIdentification`).
--
--   - `IsDHTuple g h X Y p`: $\exists x,\ X=g^x \wedge Y=h^x$.
--   - `cpAccepts g h X Y u v e s`: $g^s=uX^e$ and $h^s=vY^e$.
--   - `cpHonestTranscript` is the law of $(g^r,h^r,e,r+ex)$ for $r\leftarrow\mathbb Z_p$, $e\leftarrow C$; `cpSimTranscript` is the law of $(g^sX^{-e},h^sY^{-e},e,s)$.
--   - `CPProver` / `cpSoundGame`: an arbitrary prover commits to $(u,v)$, receives $e\leftarrow C$, responds $s$; output whether the verifier accepts.
--   - `KWProg`: a deterministic adaptive forger program with hash queries $H((u,v),m)$, signing queries and a final forgery $(m,(u,v,s))$; `Within qH qS` bounds the queries on every branch.
--   - `kwRO`: lazily sampled random oracle $H:(G\times G)\times M\to C$ from a shared table.
--   - `runReal`: honest signing with key $x$: $r\leftarrow\mathbb Z_p$, $(u,v)=(g^r,h^r)$, $e=H((u,v),m)$, $s=r+ex$.
--   - `kwEUFGame`: $x,y\leftarrow\mathbb Z_p$, $h=g^y$, key $(h,g^x,h^x)$; win iff the forgery verifies with $e=H((u,v),m)$ (same table) and $m$ was never signed.
--   - `runSim` / `kwSimGame`: same, but signing queries are simulated: $e\leftarrow C$, $s\leftarrow\mathbb Z_p$, $u=g^sX^{-e}$, $v=h^sY^{-e}$, programming $H((u,v),m):=e$ unless already set.
--   - `kwRed`: the DDH adversary that on $(X,h,Z)$ plays `kwSimGame` on key $(h,X,Z)$ and outputs "real" iff the forgery is valid.
-- source:
--   Chaum–Pedersen, CRYPTO 1992; Katz–Wang, CCS 2003; https://cryptology.city/Reductions/prime-order-ddh-to-katz-wang-signature-kw03

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification

/-!
# Chaum–Pedersen proofs and Katz–Wang signatures (CP92, KW03)

Built on `Definitions.Def_CryptologyCity_DLogIdentification` and its conventions: one fixed
group `G` with generator `g` of order `p`, exponents in `ZMod p`, `g^x` is `g ^ x.val`,
adversaries are arbitrary `PMF`-valued functions, challenges are uniform on a nonempty finite
set `C ⊆ ℤ_p`.

* **Chaum–Pedersen** (equality of discrete logarithms) for a statement `(h, X, Y)`: the prover
  knows `x` with `X = g^x`, `Y = h^x`; it sends `(u, v) = (g^r, h^r)`, receives `e`, answers
  `s = r + e x`; the verifier checks `g^s = u X^e` and `h^s = v Y^e` (`cpAccepts`).
* **Katz–Wang signatures** in the random-oracle model: `x, y ← ℤ_p`, `h = g^y`, public key
  `(h, X, Y) = (h, g^x, h^x)`. A signature on `m` is a Chaum–Pedersen transcript `(u, v, s)`
  with challenge `e = H((u, v), m)`. The random oracle `H : (G × G) × M → C` is lazily
  sampled from a table shared by the forger and the signing oracle.
* `kwRed`: the fixed reduction from a forger to DDH. On `(X, h, Z)` it runs the forger on the
  public key `(h, X, Z)`, answering signing queries with the Chaum–Pedersen simulator and
  programming `H` (`kwSimGame`), and guesses "real" iff the forgery is valid.
-/

open scoped ENNReal

universe u v

namespace CityKW

open CryptologyCity

variable {G : Type u} [Group G]

/-! ## Chaum–Pedersen -/

/-- `(g, h, X, Y)` is a Diffie–Hellman tuple: `X = g^x` and `Y = h^x` for some `x ∈ ℤ_p`. -/
def IsDHTuple (g h X Y : G) (p : ℕ) : Prop := ∃ x : ZMod p, X = g ^ x.val ∧ Y = h ^ x.val

/-- The Chaum–Pedersen verifier for statement `(h, X, Y)` accepts `(u, v, e, s)` iff
`g^s = u X^e` and `h^s = v Y^e`. -/
def cpAccepts [DecidableEq G] (g h X Y : G) {p : ℕ} (u v : G) (e s : ZMod p) : Bool :=
  decide (g ^ s.val = u * X ^ e.val ∧ h ^ s.val = v * Y ^ e.val)

/-- A Chaum–Pedersen transcript `(u, v, e, s)`. -/
abbrev CPTranscript (G : Type u) (p : ℕ) := G × G × ZMod p × ZMod p

/-- The law of an honest transcript with witness `x`: `r ← ℤ_p`, `(u, v) = (g^r, h^r)`,
`e ← C`, `s = r + e x`. -/
noncomputable def cpHonestTranscript (g h : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (x : ZMod p) : PMF (CPTranscript G p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun r =>
    (PMF.uniformOfFinset C hC).bind fun e =>
      PMF.pure (g ^ r.val, h ^ r.val, e, r + e * x)

/-- The honest-verifier simulator for statement `(h, X, Y)`: `s ← ℤ_p`, `e ← C`,
`u = g^s (X^e)⁻¹`, `v = h^s (Y^e)⁻¹`. -/
noncomputable def cpSimTranscript (g h : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p))
    (hC : C.Nonempty) (X Y : G) : PMF (CPTranscript G p) :=
  (PMF.uniformOfFintype (ZMod p)).bind fun s =>
    (PMF.uniformOfFinset C hC).bind fun e =>
      PMF.pure (g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹, e, s)

/-- A (cheating) Chaum–Pedersen prover with state `St`: a first message `(u, v)` with a state,
then a response to the challenge. -/
structure CPProver (G : Type u) (p : ℕ) (St : Type v) where
  /-- First message and state. -/
  commit : PMF (G × G × St)
  /-- Response to the challenge. -/
  respond : St → ZMod p → PMF (ZMod p)

/-- One execution of a prover against the honest verifier on statement `(h, X, Y)`; outputs
whether the verifier accepts. -/
noncomputable def cpSoundGame [DecidableEq G] (g h X Y : G) (p : ℕ) (C : Finset (ZMod p))
    (hC : C.Nonempty) {St : Type v} (P : CPProver G p St) : PMF Bool :=
  P.commit.bind fun uvSt =>
    (PMF.uniformOfFinset C hC).bind fun e =>
      (P.respond uvSt.2.2 e).bind fun s =>
        PMF.pure (cpAccepts g h X Y uvSt.1 uvSt.2.1 e s)

/-! ## Katz–Wang signatures in the random-oracle model -/

/-- A deterministic forger program against Katz–Wang signatures. `hash u v m k` asks
`H((u, v), m)`; `sign m k` asks for a signature on `m` and continues on the signature
`(u, v, s)`; `done m u v s` outputs the forgery `(m, (u, v, s))`. -/
inductive KWProg (G : Type u) (M : Type v) (p : ℕ) : Type (max u v)
  | done (m : M) (u w : G) (s : ZMod p) : KWProg G M p
  | hash (u w : G) (m : M) (k : ZMod p → KWProg G M p) : KWProg G M p
  | sign (m : M) (k : G × G × ZMod p → KWProg G M p) : KWProg G M p

namespace KWProg

variable {M : Type v} {p : ℕ}

/-- `P.Within qH qS`: on every branch, at most `qH` hash queries and `qS` signing queries. -/
def Within : KWProg G M p → ℕ → ℕ → Prop
  | done _ _ _ _, _, _ => True
  | hash _ _ _ k, qH, qS => 0 < qH ∧ ∀ e, (k e).Within (qH - 1) qS
  | sign _ k, qH, qS => 0 < qS ∧ ∀ σ, (k σ).Within qH (qS - 1)

end KWProg

variable {M : Type v}

/-- A random-oracle table: recorded points `((u, v), m)` with their answers. -/
abbrev KWTable (G : Type u) (M : Type v) (p : ℕ) := List (((G × G) × M) × ZMod p)

/-- One lazily sampled random-oracle query at `y`: the recorded answer if `y` is in the table,
otherwise a fresh `e ← C`, which is recorded. -/
noncomputable def kwRO [DecidableEq G] [DecidableEq M] {p : ℕ} (C : Finset (ZMod p))
    (hC : C.Nonempty) (T : KWTable G M p) (y : (G × G) × M) : PMF (ZMod p × KWTable G M p) :=
  match T.lookup y with
  | some e => PMF.pure (e, T)
  | none => (PMF.uniformOfFinset C hC).map fun e => (e, (y, e) :: T)

/-- Real execution with secret key `x` and `h`: a signing query on `m` samples `r ← ℤ_p`,
sets `(u, v) = (g^r, h^r)`, queries `e = H((u, v), m)` and answers `(u, v, r + e x)`. Returns
the forgery, the final table and the list of signed messages. -/
noncomputable def KWProg.runReal [DecidableEq G] [DecidableEq M] (g h : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p) :
    KWProg G M p → KWTable G M p → List M →
      PMF ((M × G × G × ZMod p) × KWTable G M p × List M)
  | .done m u w s, T, Q => PMF.pure ((m, u, w, s), T, Q)
  | .hash u w m k, T, Q => (kwRO C hC T ((u, w), m)).bind fun eT =>
      (k eT.1).runReal g h p C hC x eT.2 Q
  | .sign m k, T, Q => (PMF.uniformOfFintype (ZMod p)).bind fun r =>
      (kwRO C hC T ((g ^ r.val, h ^ r.val), m)).bind fun eT =>
        (k (g ^ r.val, h ^ r.val, r + eT.1 * x)).runReal g h p C hC x eT.2 (m :: Q)

/-- A forger: on the public key `(h, X, Y)`, a distribution over forger programs. -/
abbrev KWForger (G : Type u) (M : Type v) (p : ℕ) := G → G → G → PMF (KWProg G M p)

/-- $\mathrm{Game}^{\mathrm{euf\text{-}cma}}$ for Katz–Wang in the ROM: `x, y ← ℤ_p`,
`h = g^y`, `X = g^x`, `Y = h^x`; run the forger from an empty table; on the forgery
`(m, (u, v, s))` query `e = H((u, v), m)` and win iff `cpAccepts g h X Y u v e s` and `m` was
never signed. -/
noncomputable def kwEUFGame [DecidableEq G] [DecidableEq M] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : KWForger G M p) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (PMF.uniformOfFintype (ZMod p)).bind fun y =>
      (A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)).bind fun P =>
        (P.runReal g (g ^ y.val) p C hC x [] []).bind fun out =>
          (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
            cpAccepts g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) out.1.2.1 out.1.2.2.1 eT.1
                out.1.2.2.2 && !(out.2.2.contains out.1.1)

/-- $\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathcal A} :=
\Pr[\mathrm{Game}^{\mathrm{euf\text{-}cma}}_{\mathcal A} = 1]$. -/
noncomputable def kwEUFAdv [DecidableEq G] [DecidableEq M] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : KWForger G M p) : ℝ≥0∞ :=
  kwEUFGame g p C hC A true

/-- Simulated execution on public key `(h, X, Y)`, without any secret key. Hash queries go to
the lazily sampled oracle. A signing query on `m` samples `e ← C` and `s ← ℤ_p`, sets
`u = g^s (X^e)⁻¹`, `v = h^s (Y^e)⁻¹`, answers `(u, v, s)` and programs `H((u, v), m) := e`; if
`((u, v), m)` is already in the table it leaves the table unchanged (the answer is then not
consistent with `H`). Returns the forgery, the final table and the signed messages. -/
noncomputable def KWProg.runSim [DecidableEq G] [DecidableEq M] (g h X Y : G) (p : ℕ)
    [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) :
    KWProg G M p → KWTable G M p → List M →
      PMF ((M × G × G × ZMod p) × KWTable G M p × List M)
  | .done m u w s, T, Q => PMF.pure ((m, u, w, s), T, Q)
  | .hash u w m k, T, Q => (kwRO C hC T ((u, w), m)).bind fun eT =>
      (k eT.1).runSim g h X Y p C hC eT.2 Q
  | .sign m k, T, Q => (PMF.uniformOfFinset C hC).bind fun e =>
      (PMF.uniformOfFintype (ZMod p)).bind fun s =>
        (k (g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹, s)).runSim g h X Y p C hC
          (match T.lookup ((g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹), m) with
            | some _ => T
            | none => (((g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹), m), e) :: T)
          (m :: Q)

/-- The simulated game on public key `(h, X, Y)`: sample a program from the forger, run it in
simulation from the empty table, query `e = H((u, v), m)` on the forgery and output whether
`cpAccepts g h X Y u v e s` and `m` was never signed. -/
noncomputable def kwSimGame [DecidableEq G] [DecidableEq M] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : KWForger G M p) (h X Y : G) : PMF Bool :=
  (A h X Y).bind fun P =>
    (P.runSim g h X Y p C hC [] []).bind fun out =>
      (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
        cpAccepts g h X Y out.1.2.1 out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)

/-- The reduction from a Katz–Wang forger to DDH. On `(X, h, Z)` it plays `kwSimGame` on the
public key `(h, X, Z)` and outputs `false` ("real tuple") iff the forgery is valid. -/
noncomputable def kwRed [DecidableEq G] [DecidableEq M] (g : G) (p : ℕ) [NeZero p]
    (C : Finset (ZMod p)) (hC : C.Nonempty) (A : KWForger G M p) : DDHAdversary G :=
  fun X h Z => (kwSimGame g p C hC A h X Z).map not

end CityKW


