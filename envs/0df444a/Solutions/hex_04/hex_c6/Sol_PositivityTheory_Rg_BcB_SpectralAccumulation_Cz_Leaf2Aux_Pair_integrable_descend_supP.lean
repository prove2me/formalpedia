-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair.integrable_descend_supP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:58.248182+00:00
-- url     : https://prove2.me/submissions/a64a2839-02fa-49bb-a82d-23ac668606da

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_c3.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP
import Theorems.hex_68.hex_9b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_continuous_supP
import Theorems.hex_16.hex_fe.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_supP_nonneg
import Theorems.hex_95.hex_d0.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_supP_left
import Theorems.hex_06.hex_76.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_lintegral_supP_lt_top
import Theorems.hex_bd.hex_9d.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_aesm_descend
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_22.hex_fd.Thm_GlobalTheory_AutomorphicL2Unitary_lintegral_quotMeasure
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_IsAEOrbitSection_lintegral_quotMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate Filter Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
theorem _root_.solution (hI : IntBnd) {K : Set (GA E N)} (hK : IsCompact K) (hK0 : K.Nonempty)
    {f g : GA E N → ℂ} (hf : GrowP f) (hg : GrowQ g) :
    Integrable (descend (latticeGL E N) (supP K f g))
      (quotMeasure (latticeGL E N) (Measure.haar : Measure (GA E N))) := by
  have hl : LeftInv (latticeGL E N) (supP K f g) := supP_left hf.2.1 hg.2.1
  refine ⟨?_, ?_⟩
  · exact aesm_descend (continuous_supP hK hf.1 hg.1) hl
  rw [hasFiniteIntegral_iff_enorm, lintegral_quotMeasure (isFundamentalDomain_stdDom _ _)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) (lintegral_supP_lt_top hI hK hK0 hf hg)
  rw [hl.descend_mk, ← ofReal_norm, Real.norm_of_nonneg (supP_nonneg _ _ _ _)]
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
