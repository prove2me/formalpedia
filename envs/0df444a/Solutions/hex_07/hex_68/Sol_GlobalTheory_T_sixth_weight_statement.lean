-- Prove2me | solution 1 for GlobalTheory.T.sixth_weight_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:05:59.919269+00:00
-- url     : https://prove2.me/submissions/8a8a1a44-30db-4a1d-acab-5cf45ab914d3

import Mathlib
import Definitions.hex_d5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthWeightStatement
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthWeightStatementStatement
import Theorems.hex_b8.hex_3d.Thm_GlobalTheory_FrobeniusCharacterNorms_sixth_weight_purity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PurityStringWeight := by
  first | exact @GlobalTheory.FrobeniusCharacterNorms.sixth_weight_purity | exact GlobalTheory.FrobeniusCharacterNorms.sixth_weight_purity | (intros; apply GlobalTheory.FrobeniusCharacterNorms.sixth_weight_purity <;> assumption)
end _root_.GlobalTheory.T
