-- Prove2me | solution 1 for GlobalTheory.T.faltings_statement_of_flat_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T07:12:33.992377+00:00
-- url     : https://prove2.me/submissions/0a031d66-3026-47f5-9106-b7133b2467cb

import Mathlib
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaltingsStatementOfFlatHeight
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_cb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaltingsStatementOfFlatHeightStatement
import Theorems.hex_5e.hex_0a.Thm_GlobalTheory_HalfFalt_faltSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → FlatHt → FaltSt := by
  first | exact @GlobalTheory.HalfFalt.faltSt | exact GlobalTheory.HalfFalt.faltSt | (intros; apply GlobalTheory.HalfFalt.faltSt <;> assumption)
end _root_.GlobalTheory.T
