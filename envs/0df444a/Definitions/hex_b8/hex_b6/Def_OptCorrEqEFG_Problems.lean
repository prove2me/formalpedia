-- Prove2me | Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
-- name    : OptCorrEqEFG_Problems
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:03.646481+00:00
-- url     : https://prove2.me/theorems/b8b6afd2-0d19-562b-ab98-a9c6764ed280
-- title:
--   The Threshold and Any problems
-- statement:
--   1. **Threshold-X** for X ∈ {NFCE, NFCCE, EFCE, EFCCE, AFCE, AFCCE}: the instance $(G,\omega,\lambda)$ is a yes-instance if some correlation plan $\mu$ that is an X-equilibrium has $\mathbb E_\mu(\omega)\ge\lambda$.
--   2. **Threshold-Nash**: some behavioral Nash equilibrium $\tau$ has $\mathbb E_\tau(\omega)\ge\lambda$.
--   3. The **language** of a decision problem is the set of bit strings of its yes-instances (strings coding no valid instance are not in it).
--   4. **Any-pure-X**: the game has a pure profile whose Dirac plan is an X-equilibrium.
--   5. **Any-Nash** (search problem with real-valued solutions): instances are valid games, the solutions of a game are the vectors $(\tau(I)(a))$ (one coordinate per triple player–information set–action, lexicographic order) of its behavioral Nash equilibria.
--   6. **Any-NFCE**: the same instances; the solutions are the vectors of behavioral profiles $\tau$ whose product correlation plan is an NFCE.
--
--   **Formalization Note** The paper does not fix how an Any-NFCE solution is written (an NFCE may need exponential support). Item 6 reads it through behavioral profiles, following the paper's remark that a mixed profile is a correlation plan (p. 18) and its derivation of Corollary 21 from Theorem 5.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 1, p. 3; Section 6, pp. 17–18; Appendix H, pp. 50–51

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
import Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral
import Definitions.hex_d0.hex_6a.Def_OptCorrEqEFG_Encoding
import Definitions.hex_96.hex_52.Def_FixpReciprocal_RealSearch

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical
open OnlineCRS.Combine FixpReciprocal

/-!
# The Threshold and Any problems

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Section 1 (p. 3), Section 6 (pp. 17–18) and
Appendix H (pp. 50–51).

* **Threshold-X**: given an instance `(G, ω, λ)` (a game with perfect recall, `n` players, a linear
  objective `ω` and a rational threshold `λ`, all in binary), is there an X-equilibrium `μ` with
  `E_μ(ω) ≥ λ`? For a correlated notion X the equilibrium is a correlation plan; for Nash it is a
  behavioral strategy profile (p. 18, p. 51, (40): `ω(U_1, …, U_n) ≥ λ`).
* **Any-X** for a pure notion (Theorem 4): given a game, is there a pure X-equilibrium, i.e. a pure
  profile whose Dirac plan is an X-equilibrium?
* **Any-Nash** and **Any-NFCE** (Theorem 5, Corollary 21) are search problems with real-valued
  solutions in the sense of Etessami and Yannakakis (2010), stated with the published
  `FixpReciprocal.RealSearch`: an instance is a valid game, the solution vector lists the
  probabilities `τ(I)(a)` of a behavioral profile, one coordinate per triple
  `(player, information set, action)` in the order of `actTriples`.

**Formalization Note.**
* A decision problem is the language of the bit strings `encBool x` of its yes-instances `x`;
  strings that encode no valid instance are not in it.
* **Corollary 21 (reading).** An NFCE may need exponential support, and the paper does not say how
  an Any-NFCE solution is written. Any-NFCE is read with the representation that the paper's
  remark "a mixed strategy profile ... can also be seen as a correlation plan" (p. 18) and its
  proof route via Theorem 5 suggest: a solution is a behavioral profile `τ` whose product
  correlation plan `prodPlan τ` (independent mixing at every information set) is an NFCE.
-/

/-- An equilibrium notion for correlation plans, on games with nodes `Fin N`. -/
def Notion : Type := ∀ {N : ℕ} (G : EFG (Fin N)), (G.Prof → ℝ) → Prop

/-- NFCE as a notion. -/
def nfce : Notion := fun G μ => G.IsNFCE μ
/-- NFCCE as a notion. -/
def nfcce : Notion := fun G μ => G.IsNFCCE μ
/-- EFCE as a notion. -/
def efce : Notion := fun G μ => G.IsEFCE μ
/-- EFCCE as a notion. -/
def efcce : Notion := fun G μ => G.IsEFCCE μ
/-- AFCE as a notion. -/
def afce : Notion := fun G μ => G.IsAFCE μ
/-- AFCCE as a notion. -/
def afcce : Notion := fun G μ => G.IsAFCCE μ

/-- **Threshold-X** (p. 3; p. 25 for `E_μ(ω)`): the instance `(G, ω, λ)` has a correlation plan
`μ` which is an X-equilibrium with `E_μ(ω) ≥ λ`. -/
def Threshold (X : Notion) (x : ThrInst) : Prop :=
  ∃ μ : x.1.game.toEFG.Prof → ℝ, x.1.game.toEFG.IsPlan μ ∧ X x.1.game.toEFG μ ∧
    (x.1.thr : ℝ) ≤ x.1.game.toEFG.expObj μ x.1.omega

/-- **Threshold-Nash** (p. 18, p. 51): the instance has a behavioral Nash equilibrium `τ` with
`E_τ(ω) ≥ λ`. -/
def ThresholdNash (x : ThrInst) : Prop :=
  ∃ τ : x.1.game.toEFG.BProf, x.1.game.toEFG.IsBehavioral τ ∧ x.1.game.toEFG.IsNash τ ∧
    (x.1.thr : ℝ) ≤ x.1.game.toEFG.bexpObj τ x.1.omega

/-- The language of a decision problem on Threshold instances: the bit strings of its
yes-instances. -/
def thrLang (P : ThrInst → Prop) : Set (List Bool) :=
  {w | ∃ x : ThrInst, x.1.encBool = w ∧ P x}

/-- The language of a decision problem on games: the bit strings of its yes-instances. -/
def gameLang (P : GameInst → Prop) : Set (List Bool) :=
  {w | ∃ d : GameInst, d.1.encBool = w ∧ P d}

/-- **Any-pure-X** (Theorem 4): the game has a pure X-equilibrium. -/
def AnyPure (X : Notion) (d : GameInst) : Prop :=
  ∃ σ : d.1.toEFG.Prof, X d.1.toEFG (d.1.toEFG.dirac σ)

/-- The triples `(player, information set, action)` of a game, in lexicographic order: the
coordinates of a behavioral profile. -/
def actTriples (d : EFGData) : List (ℕ × ℕ × ℕ) :=
  (List.range d.n).flatMap fun i =>
    (List.range (d.acts.getD i []).length).flatMap fun I =>
      (List.range ((d.acts.getD i []).getD I 0)).map fun a => (i, I, a)

/-- The behavioral profile written by the vector `x`: `τ(I)(a)` is the coordinate of the triple
`(i, I, a)` in `actTriples`. -/
noncomputable def bprofOf (d : EFGData) {m : ℕ} (x : Fin m → ℝ) : d.toEFG.BProf :=
  fun i I a => lookup x ((actTriples d).idxOf (i.val, I.val, a.val))

/-- **Any-Nash** as a search problem with real-valued solutions (Theorem 5): the solutions of a
game are the vectors of its behavioral Nash equilibria. -/
noncomputable def anyNash : RealSearch where
  Inst := GameInst
  enc := fun d => EFGData.encData d.1
  enc_injective := fun _ _ h => Subtype.ext (EFGData.encData_injective h)
  dim := fun d => (actTriples d.1).length
  Sol := fun d => {x | d.1.toEFG.IsBehavioral (bprofOf d.1 x) ∧ d.1.toEFG.IsNash (bprofOf d.1 x)}

/-- **Any-NFCE** as a search problem with real-valued solutions (Corollary 21, with the
representation of the Formalization Note): the solutions of a game are the vectors of the
behavioral profiles whose product correlation plan is an NFCE. -/
noncomputable def anyNFCE : RealSearch where
  Inst := GameInst
  enc := fun d => EFGData.encData d.1
  enc_injective := fun _ _ h => Subtype.ext (EFGData.encData_injective h)
  dim := fun d => (actTriples d.1).length
  Sol := fun d => {x | d.1.toEFG.IsBehavioral (bprofOf d.1 x) ∧
    d.1.toEFG.IsNFCE (d.1.toEFG.prodPlan (bprofOf d.1 x))}

end OptCorrEqEFG


