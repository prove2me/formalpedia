-- Prove2me | solution 1 for GlobalTheory.LTTateC.isClosed_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:43:01.308721+00:00
-- url     : https://prove2.me/submissions/187b0eed-cdc1-4dc0-a064-58c09b8ffd87

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_LTTateC_norm_le_one_iff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_79.hex_c6.Thm_Formalism_MainNotions_Gaps_LevGap_compact_Ov
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB GlobalTheory.LocDict
open Filter Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LTTateC
theorem _root_.solution (j : w.adicCompletion E →+* Om l) (hj : Continuous j) : IsClosed (Set.range j) := by
  have h1 : IsCompact (w.adicCompletionIntegers E : Set (w.adicCompletion E)) :=
    isCompact_iff_compactSpace.2 (Formalism.MainNotions.Gaps.LevGap.compact_Ov w)
  have h2 := (h1.image hj).isClosed
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hy 1 one_pos
  have h3 : y - j x ∈ j '' (w.adicCompletionIntegers E : Set (w.adicCompletion E)) := by
    refine h2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨_, ⟨x', rfl⟩, hx'⟩ := Metric.mem_closure_iff.1 hy (min ε 1) (lt_min hε one_pos)
    refine ⟨_, ⟨x' - x, ?_, rfl⟩, ?_⟩
    · show Valued.v (x' - x) ≤ 1
      rw [← norm_le_one_iff j hj, map_sub, ← dist_eq_norm]
      refine (IsUltrametricDist.dist_triangle_max _ y _).trans (max_le ?_ hx.le)
      rw [dist_comm]
      exact (hx'.trans_le (min_le_right _ _)).le
    · rw [map_sub, dist_sub_right]
      exact hx'.trans_le (min_le_left _ _)
  obtain ⟨x', -, hx'⟩ := h3
  exact ⟨x' + x, by rw [map_add, hx', sub_add_cancel]⟩
end GlobalTheory.LTTateC
