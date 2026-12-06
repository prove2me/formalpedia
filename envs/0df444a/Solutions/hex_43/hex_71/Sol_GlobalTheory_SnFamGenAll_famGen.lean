-- Prove2me | solution 1 for GlobalTheory.SnFamGenAll.famGen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:13.62548+00:00
-- url     : https://prove2.me/submissions/0a2ba780-c0ce-4608-b5ef-a0d87c8fac16

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericTermsScalarClassesFormFamilyStatement
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CorankOneScalarPairSymmetricStatement
import Definitions.hex_d5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarCorankOnePairsTransStatement
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamily
import Theorems.hex_01.hex_c7.Thm_GlobalTheory_T_corank_one_scalar_pair_symmetric
import Theorems.hex_99.hex_42.Thm_GlobalTheory_T_genericTerms_scalarClasses_form_family
import Theorems.hex_af.hex_8b.Thm_GlobalTheory_T_scalarCorankOnePairs_trans
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SnFamGenAll
theorem solution : GlobalTheory.SnFam.FamGen := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, ?_⟩
  intro C' Cl _ _ D large₂ X Y u u' _
  have hG : ∀ t : TauC Y u u', t ∈ (Y.tO u u').genSet → t.G ≠ 0 := by
    intro t ht h0
    have h1 : (Y.tO u u').G t ≠ 0 := ht.1
    apply h1
    show Gt t = 0
    simp [Gt, h0]
  exact GlobalTheory.T.genericTerms_scalarClasses_form_family D X Y u u'
    (fun t ht t' ht' _ hs hc => GlobalTheory.T.corank_one_scalar_pair_symmetric D X Y u u' t t' (hG t ht) (hG t' ht') hs hc)
    (fun t ht t' ht' t'' ht'' _ _ hs hc hs' hc' =>
      GlobalTheory.T.scalarCorankOnePairs_trans D X Y u u' t t' t'' (hG t ht) (hG t' ht') (hG t'' ht'') hs hc hs' hc')
