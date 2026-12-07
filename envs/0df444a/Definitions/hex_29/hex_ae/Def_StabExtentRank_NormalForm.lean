-- Prove2me | Definitions.hex_29.hex_ae.Def_StabExtentRank_NormalForm
-- name    : StabExtentRank_NormalForm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:19.385801+00:00
-- url     : https://prove2.me/theorems/29ae925c-8d22-56fc-ba74-02ca586f9398
-- title:
--   $|+^m\rangle$, diagonal Cliffords, $\Pi_A$, and the uniform averages over maximal commuting subgroups and over Cliffords modulo phase
-- statement:
--   Objects of Appendices A–B.
--
--   1. $|+^m\rangle=H^{\otimes m}|0^m\rangle$, every amplitude equal to $2^{-m/2}$.
--   2. A **diagonal Clifford** is a Clifford unitary that is diagonal in the computational basis.
--   3. For $A\subseteq\mathbb F_2^m$, $\Pi_A=\sum_{x\in A}|x\rangle\langle x|$.
--   4. For $G$ **uniformly random among the maximal commuting subgroups** of $\bar{\mathcal P}_m$, $\mathbb E_G f(G)$ is the average of $f$ over this finite set of subgroups.
--   5. For $F$ a **uniformly random Clifford modulo global phase**, $\mathbb E_F f(F)$ is the average over the finitely many classes $\{e^{i\theta}U:\theta\in\mathbb R\}$ of Clifford unitaries of the value of $f$ at a representative of the class; it is used only for phase-invariant $f$.
--
--   These objects state the affine normal form and the random-basis lemma behind the state-to-operator reduction.
--
--   **Formalization Note** The representative of a phase class is chosen with `Classical.epsilon`; for phase-invariant $f$ (the only use) the average does not depend on the choice.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Appendix A, Lemmas A.1-A.2, pp. 28-29; Appendix B, p. 30

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

/-!
Objects of Appendices A-B of Sinha and Lovitz, *Improved bounds on stabilizer extent and Clifford
rank* (arXiv:2610.06819v1), pp. 28-30: the state `|+^m⟩`, diagonal Cliffords, projectors onto
computational-basis subsets, and the two uniform averages of Lemma A.2 (over maximal commuting
subgroups of `P̄_m`, and over the Clifford group modulo global phase).
-/

open Matrix StabilizerRank

namespace StabExtentRank

variable {m : ℕ}

/-- The state `|+^m⟩ = H^{⊗m}|0^m⟩`, every amplitude `2^{-m/2}`. -/
noncomputable def plusState (m : ℕ) : QState m := fun _ => ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℂ)

/-- A diagonal Clifford: a Clifford unitary that is diagonal in the computational basis. -/
def IsDiagClifford (D : Op m) : Prop := IsCliffordUnitary D ∧ D.IsDiag

open Classical in
/-- `Π_A = ∑_{x ∈ A} |x⟩⟨x|` for a set `A ⊆ 𝔽₂^m` of computational-basis labels. -/
noncomputable def suppProj (A : Set (Fin m → ZMod 2)) : Op m :=
  Matrix.diagonal fun x => if bitVec x ∈ A then 1 else 0

/-- The set of maximal commuting subgroups of `P̄_m` (a finite set). -/
def maxCommSet (m : ℕ) : Set (AddSubgroup (PBar m)) := {G | IsMaxCommuting G}

/-- The expectation of `f(G)` for `G` uniformly random among the maximal commuting subgroups of
`P̄_m`: the average of `f` over the finite set `maxCommSet m`. -/
noncomputable def avgMaxComm (f : AddSubgroup (PBar m) → ℝ) : ℝ :=
  (∑ᶠ G ∈ maxCommSet m, f G) / (maxCommSet m).ncard

/-- The classes of the Clifford group modulo global phase: the sets `{e^{iθ} U : θ ∈ ℝ}` for
Clifford unitaries `U` (a finite set of classes). -/
def cliffPhaseClasses (m : ℕ) : Set (Set (Op m)) :=
  {O | ∃ U : Op m, IsCliffordUnitary U ∧
    O = {V | ∃ θ : ℝ, V = Complex.exp (θ * Complex.I) • U}}

/-- The expectation of `f(F)` for `F` a uniformly random Clifford modulo global phase: the average
over the classes of `cliffPhaseClasses m` of `f` evaluated at a representative of the class
(chosen by `Classical.epsilon`; used only for phase-invariant `f`). -/
noncomputable def avgCliffModPhase (f : Op m → ℝ) : ℝ :=
  (∑ᶠ O ∈ cliffPhaseClasses m, f (Classical.epsilon fun U => U ∈ O)) /
    (cliffPhaseClasses m).ncard

end StabExtentRank


