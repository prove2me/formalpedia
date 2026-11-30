-- Prove2me | solution 1 for GlobalTheory.RealSpan.inNil_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:48:31.638292+00:00
-- url     : https://prove2.me/submissions/706fdb6b-c3c9-4357-9de4-12127beb72f5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_93.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsMore
import Definitions.hex_cb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticeProperties
import Theorems.hex_fc.hex_e5.Thm_GlobalTheory_RealSpan_span_image_univ
import Theorems.hex_54.hex_a9.Thm_GlobalTheory_RealSpan_map_mulVec_mem
import Theorems.hex_f6.hex_04.Thm_GlobalTheory_RealSpan_map_mulVec_eq_zero
import Theorems.hex_df.hex_4d.Thm_GlobalTheory_RealSpan_isSkew_map
import Theorems.hex_1b.hex_58.Thm_GlobalTheory_PerpBaseChange_perpSet_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.RealSpan
variable {E A : Type} [Field E] [CommRing A] {n : ℕ}
variable (σ : E →+* E) (s : A →+* A) (ι : E →+* A) (hc : ∀ e, s (ι e) = ι (σ e))
  (J : Matrix (Fin n) (Fin n) E)
include hc
namespace GlobalTheory.RealSpan
theorem _root_.solution (W : Submodule E (Fin n → E)) (Y : Matrix (Fin n) (Fin n) E) (h : InNil σ J W Y) :
    InNil s (J.map ι) (Submodule.span A ((fun w : Fin n → E => fun i => ι (w i)) '' (W : Set (Fin n → E))))
      (Y.map ι) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨isSkew_map σ s ι hc J Y h1, fun u => ?_, fun u hu => ?_, map_mulVec_eq_zero ι Y _ h4⟩
  · rw [GlobalTheory.PerpBaseChange.perpSet_baseChange E A σ s ι n J W hc]
    exact map_mulVec_mem ι Y Set.univ _ (fun u _ => h2 u) u (by rw [span_image_univ]; trivial)
  · rw [GlobalTheory.PerpBaseChange.perpSet_baseChange E A σ s ι n J W hc] at hu
    exact map_mulVec_mem ι Y _ _ h3 u hu
end GlobalTheory.RealSpan
