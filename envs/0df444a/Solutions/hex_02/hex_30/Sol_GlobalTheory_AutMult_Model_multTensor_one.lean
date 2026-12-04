-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.multTensor_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:02:36.68499+00:00
-- url     : https://prove2.me/submissions/39ce1cbc-c6a6-4b5b-9bfb-7a53e036055a

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1f.hex_0a.Thm_GlobalTheory_AutMult_mem_homTensor
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
namespace GlobalTheory.AutMult.Model
theorem _root_.solution {G G₁ G₂ K : Type} [Group G] [Group G₁] [Group G₂] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (hj : ∀ g, ∃ a b, j₂ a * j₁ b = g) (ρ : G →* (K →L[ℂ] K)) (U : Submodule ℂ K) :
    multTensor j₁ j₂ (Representation.trivial ℂ G₁ ℂ) (charRep 1) ρ U = multIn (charRep 1) ρ U := by
  refine LinearEquiv.rank_eq
    { toFun := fun T => ⟨T.1 1, (mem_homTensor.1 T.2).1 1, fun g x => ?_⟩
      invFun := fun S => ⟨LinearMap.toSpanSingleton ℂ _ S.1, mem_homTensor.2 ⟨fun w y => U.smul_mem w (S.2.1 y),
        fun g w y => ?_, fun g w y => ?_⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun T => Subtype.ext (LinearMap.ext_ring (one_smul _ _))
      right_inv := fun S => Subtype.ext (one_smul _ _) }
  · obtain ⟨a, b, rfl⟩ := hj g
    rw [map_mul ρ, mul_apply_eq_comp]
    exact ((mem_homTensor.1 T.2).2.2 a 1 x).trans (congrArg _ ((mem_homTensor.1 T.2).2.1 b 1 x))
  · have := S.2.2 (j₁ g) y
    change w • S.1 y = ρ (j₁ g) (w • S.1 y)
    rw [map_smul, ← this]
    exact congrArg (w • S.1 ·) (one_mul y).symm
  · change w • S.1 (charRep 1 (j₂ g) y) = ρ (j₂ g) (w • S.1 y)
    rw [map_smul, ← S.2.2 (j₂ g) y]
end GlobalTheory.AutMult.Model
