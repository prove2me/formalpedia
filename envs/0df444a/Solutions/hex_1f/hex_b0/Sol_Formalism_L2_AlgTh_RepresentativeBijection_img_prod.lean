-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.img_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:48:43.274747+00:00
-- url     : https://prove2.me/submissions/e1fc4d8f-67e3-4c5a-9e06-a6898b9daff0

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_48.hex_57.Thm_P2M_Formalism_L2_AlgTh_RepresentativeBijection_mem_imgLat__3cf8f727b5e7
import Theorems.hex_ea.hex_1b.Thm_Formalism_L2_AlgTh_RepresentativeBijection_mem_prodSub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [Fintype I] [DecidableEq I]
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution (g : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ)) (Λ : AddSubgroup (n → ℂ)) :
    imgLat ((powEquiv (eP n I) g : (Fin 4 × (n × I) → ℂ) ≃ₗ[ℂ] (Fin 4 × (n × I) → ℂ)) :
        (Fin 4 × (n × I) → ℂ) →ₗ[ℂ] (Fin 4 × (n × I) → ℂ)) (pow4 (latPow I Λ)) =
      prodSub (eP n I) (imgLat (g : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) := by
  ext y
  rw [mem_imgLat', mem_prodSub]
  simp only [mem_imgLat']
  constructor
  · intro h i
    show ∀ a, _
    intro a
    exact h a i
  · intro h a
    show ∀ i, _
    intro i
    exact h i a
end Formalism.L2.AlgTh.RepresentativeBijection
