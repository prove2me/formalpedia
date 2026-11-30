-- Prove2me | Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:26.230665+00:00
-- url     : https://prove2.me/theorems/17a23131-6ae6-4ec5-9bd2-4488413fcdbf
-- title:
--   Small On Walls Near Discriminant
-- statement:
--   Definitions and structural lemmas for Small On Walls Near Discriminant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly.WallNear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
def VanNear (P : Pol ι N) (τ : ι) (a b : Fin N) : Prop :=
  ∃ U : Set (ι → Fin N → ℝ), IsOpen U ∧ (∃ x ∈ U, x τ a = x τ b) ∧
    ∀ x ∈ U, x τ a = x τ b → ev x P = 0
noncomputable def antiSub (ι : Type) [Fintype ι] [DecidableEq ι] (N j n : ℕ) : Submodule ℝ (Pol ι N) where
  carrier := {P | P.IsHomogeneous n ∧ AntiL j P}
  add_mem' := fun {P Q} hP hQ => ⟨hP.1.add hQ.1, fun τ a b h1 h2 => by
    rw [map_add, hP.2 τ a b h1 h2, hQ.2 τ a b h1 h2, neg_add]⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun τ a b _ _ => by simp⟩
  smul_mem' := fun c P hP => ⟨(homogeneousSubmodule (ι × Fin N) ℝ n).smul_mem c hP.1,
    fun τ a b h1 h2 => by rw [map_smul, hP.2 τ a b h1 h2, smul_neg]⟩
end GlobalTheory.FlagPoly.WallNear


