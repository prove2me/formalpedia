-- Prove2me | solution 1 for GlobalTheory.OrbitArchSlope.exists_sb_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:28.974181+00:00
-- url     : https://prove2.me/submissions/b18d5156-c729-4372-851a-1f07f938d56b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartz
import Theorems.hex_e9.hex_6f.Thm_Formalism_MainNotions_Gaps_LevGap_isCompact_intAd
import Theorems.hex_4c.hex_4e.Thm_Formalism_MainNotions_Gaps_LevGap_isOpen_intAd
import Theorems.hex_f1.hex_b2.Thm_Formalism_MainNotions_Gaps_LevGap_t2Space_adeleRing_numberField
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_fb.hex_9b.Thm_GlobalTheory_LocFlat_CFac_Span_indicator_one_mem_SB
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory GlobalTheory.OrbitArchSlope
namespace GlobalTheory.OrbitArchSlope
theorem _root_.solution (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] :
    ∃ g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F), ∃ y, g y ≠ 0 := by
  haveI : T2Space (FiniteAdeleRing (𝓞 F) F) := Formalism.MainNotions.Gaps.LevGap.t2Space_adeleRing_numberField
  let W : Set (κ → FiniteAdeleRing (𝓞 F) F) := Set.univ.pi fun _ => (Formalism.UG.intAd F : Set _)
  have hc : IsCompact W := isCompact_univ_pi fun _ => Formalism.MainNotions.Gaps.LevGap.isCompact_intAd
  have ho : IsOpen W := isOpen_set_pi Set.finite_univ fun _ _ => Formalism.MainNotions.Gaps.LevGap.isOpen_intAd
  have h0 : (0 : κ → FiniteAdeleRing (𝓞 F) F) ∈ W := fun i _ => (Formalism.UG.intAd F).zero_mem
  refine ⟨W.indicator 1, GlobalTheory.LocFlat.CFac.Span.indicator_one_mem_SB hc ⟨hc.isClosed, ho⟩, 0, ?_⟩
  rw [Set.indicator_of_mem h0]
  exact one_ne_zero
end GlobalTheory.OrbitArchSlope
