-- Prove2me | solution 1 for PI.NGStepBBW.memO_of_memR_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:16:15.2379+00:00
-- url     : https://prove2.me/submissions/eee5d228-538d-41c9-b85a-18304c223dd8

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.NGStepBBW
theorem _root_.solution {M : Model F E} {g : SplitG M.L} (h : M.split = some g) {x : E}
    (hx : x ∈ M.R) : x ∈ M.L.O := by
  unfold Model.R at hx
  rw [h] at hx
  rw [Subring.mem_comap, Subring.mem_map] at hx
  obtain ⟨⟨a, b⟩, -, hxe⟩ := hx
  rw [M.L.O_def]
  refine ⟨(Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b),
    (Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b), ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_C]
  apply g.e.injective
  have hxe' : g.e x = ((a : F), (b : F)) := hxe.symm
  have e1 : g.e (x - algebraMap F E (algebraMap 𝒪[F] F a)) = (0, (b : F) - a) := by
    rw [map_sub, AlgEquiv.commutes, hxe']
    exact Prod.ext (sub_self _) rfl
  have e2 : g.e (x - algebraMap F E (algebraMap 𝒪[F] F b)) = ((a : F) - b, 0) := by
    rw [map_sub, AlgEquiv.commutes, hxe']
    exact Prod.ext rfl (sub_self _)
  rw [map_zero, map_mul, IsScalarTower.algebraMap_apply 𝒪[F] F E, IsScalarTower.algebraMap_apply 𝒪[F] F E, e1, e2]
  exact Prod.ext (zero_mul _) (mul_zero _)
end PI.NGStepBBW
