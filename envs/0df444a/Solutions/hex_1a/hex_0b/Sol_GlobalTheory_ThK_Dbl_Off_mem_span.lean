-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:26:11.922964+00:00
-- url     : https://prove2.me/submissions/f0a10f2f-7f2e-46a5-895d-52407bec3514

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_36.hex_34.Thm_GlobalTheory_ThK_Dbl_Off_incV_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl.Off
theorem _root_.solution {C : Matrix (Fin n) (Fin n) E} {w : Fin n → AE F E} :
    w ∈ Submodule.span (AE F E) (incV F '' (LinearMap.range C.mulVecLin : Set (Fin n → E))) ↔ ∃ x, incM F C *ᵥ x = w := by
  constructor
  · refine fun h => (Submodule.span_le (p := LinearMap.range (incM F C).mulVecLin)).2 ?_ h
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, (incV_mul C v).symm⟩
  · rintro ⟨x, rfl⟩
    rw [mulVec_eq_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨Pi.single i 1, mulVec_single_one C i⟩, rfl⟩)
end GlobalTheory.ThK.Dbl.Off
