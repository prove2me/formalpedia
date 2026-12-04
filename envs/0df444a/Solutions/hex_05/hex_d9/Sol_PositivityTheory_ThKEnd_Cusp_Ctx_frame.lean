-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.Ctx.frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:27:01.417868+00:00
-- url     : https://prove2.me/submissions/5da17c5a-0dd4-4090-8e0f-39386e97ab44

import Definitions.hex_d2.hex_94.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_IsAvLeft
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvLine
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_7f.hex_d8.Thm_GlobalTheory_FrameStep_exists_dual
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_08.hex_43.Thm_PositivityTheory_ThKEnd_Cusp_exists_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKEnd.Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d j : ℕ}
  {W : Spc F E d} {u u' : Matrix (Fin d) (Fin j) E}
namespace PositivityTheory.ThKEnd.Cusp
namespace Ctx
theorem _root_.solution (C : Ctx σ W) (U : Submodule E (Fin d → E)) (hU : ∀ x ∈ U, ∀ y ∈ U, form σ W.J x y = 0) :
    ∃ u u' : Matrix (Fin d) (Fin (Module.finrank E U)) E, colSp u = U ∧ Fr (σ : E →+* E) W.J u u' := by
  let b := Module.finBasis E U
  let u : Matrix (Fin d) (Fin (Module.finrank E U)) E := Matrix.of fun i k => (b k).1 i
  obtain ⟨u', h⟩ := exists_dual (c := (σ : E →+* E)) (J := W.J) (u := u) (GlobalTheory.SiegelSet.sigma_sigma C.cm) (Matrix.ext C.skew) C.det
    (Matrix.mulVec_injective_iff.2 (b.linearIndependent.map' U.subtype U.ker_subtype)) (Matrix.ext fun a k => by
      rw [Matrix.mul_assoc]; exact hU _ (b a).2 _ (b k).2)
  refine ⟨u, u', ?_, h⟩
  have := congrArg (Submodule.map U.subtype) b.span_eq
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
end Ctx
end PositivityTheory.ThKEnd.Cusp
