-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.LocalPlacePositivity.exists_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:00:52.827838+00:00
-- url     : https://prove2.me/submissions/32f14790-bdb6-4904-8576-94f191c67192

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_e3.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_CVEmbInfSelf
import Theorems.hex_ac.hex_97.Thm_PositivityTheory_Rg_BcB_CV_LocalPlacePositivity_exists_ginv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
theorem _root_.solution (v : InfinitePlace E) (W : Submodule E (Fin n → E)) :
    ∃ L : Matrix (Fin (Module.finrank E W)) (Fin n) ℂ, L * (basisMat W).map v.embedding = 1 := by
  obtain ⟨B, hB⟩ := exists_ginv (basisMat W)
  have hinj : Function.Injective (basisMat W).mulVec := by
    refine Matrix.mulVec_injective_iff.2 ?_
    exact (Module.finBasis E W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hBM : B * basisMat W = 1 := by
    apply Matrix.mulVec_injective
    funext c
    apply hinj
    rw [Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB]
  refine ⟨B.map v.embedding, ?_⟩
  rw [← Matrix.map_mul, hBM, Matrix.map_one _ (map_zero _) (map_one _)]
end PositivityTheory.Rg.BcB.CV.LocalPlacePositivity
