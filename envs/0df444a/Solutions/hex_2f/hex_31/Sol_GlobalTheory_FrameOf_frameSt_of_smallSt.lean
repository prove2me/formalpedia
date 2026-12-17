-- Prove2me | solution 1 for GlobalTheory.FrameOf.frameSt_of_smallSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:18.653729+00:00
-- url     : https://prove2.me/submissions/610dda65-ffc9-456d-82a4-477c7314a01a

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleEmbeddingExtensionStatement
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleClassesRationalLiftFormsLevelStatement
import Definitions.hex_50.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfAtSmallPlaceStatement
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaAtSmallPlaceStatement
import Definitions.hex_56.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlaceStatement
import Definitions.hex_d5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameAtSmallPlaceStatement
import Definitions.hex_06.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermutationAtSmallPlaceStatement
import Definitions.hex_44.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutationAtSmallPlaceStatement
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsAtSmallPlaceStatement
import Definitions.hex_f5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatement
import Theorems.hex_3b.hex_41.Thm_GlobalTheory_FrameOf_inRange_and
import Theorems.hex_46.hex_99.Thm_GlobalTheory_FrameOf_inRange_imp
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_FrameOf_frameAt_of
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_be.hex_21.Thm_GlobalTheory_T_character_at_small_place
import Theorems.hex_f9.hex_98.Thm_GlobalTheory_T_commutation_at_small_place
import Theorems.hex_ef.hex_8d.Thm_GlobalTheory_T_half_at_small_place
import Theorems.hex_c3.hex_3c.Thm_GlobalTheory_T_kappa_at_small_place
import Theorems.hex_47.hex_32.Thm_GlobalTheory_T_permutation_at_small_place
import Theorems.hex_e2.hex_31.Thm_GlobalTheory_T_reads_at_small_place
import Theorems.hex_f7.hex_1b.Thm_GlobalTheory_T_tame_at_small_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameOf
namespace GlobalTheory.FrameOf
theorem _root_.solution : SmallSt → FrameSt := by
  intro hS
  have h := inRange_and hS (inRange_and GlobalTheory.T.half_at_small_place (inRange_and GlobalTheory.T.kappa_at_small_place (inRange_and GlobalTheory.T.character_at_small_place (inRange_and GlobalTheory.T.tame_at_small_place
    (inRange_and GlobalTheory.T.permutation_at_small_place (inRange_and GlobalTheory.T.commutation_at_small_place GlobalTheory.T.reads_at_small_place))))))
  refine inRange_imp h fun Fm x hx i p j P W w hD hq => ?_
  obtain ⟨hs, hh, hk, hc, ht, hp, hcm, hr⟩ := hq
  exact frameAt_of p j P W w hD.Nr (hh hs) (hk hs) (hc hs) (ht hs) (hp hs) (hcm hs) (hr hs)
end GlobalTheory.FrameOf
