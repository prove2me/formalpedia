-- Prove2me | solution 1 for GlobalTheory.TiesOnObj.ties_onObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:16:14.424485+00:00
-- url     : https://prove2.me/submissions/84a5a1ee-6a45-4dc7-bf30-b8498112813c

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDegreeOfPrintsStatement
import Definitions.hex_e5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeAsIntegralStatement
import Definitions.hex_a8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSelfIntersectionFormulaStatement
import Definitions.hex_dc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveIffPlurisubharmonicStatement
import Definitions.hex_a7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeOfPrintsStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibility
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_15.hex_0c.Thm_GlobalTheory_T_arithmetic_degree_of_known_theorems
import Theorems.hex_ef.hex_85.Thm_GlobalTheory_T_arithmetic_self_intersection_formula
import Theorems.hex_e3.hex_71.Thm_GlobalTheory_T_geometric_degree_as_integral
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_T_height_degree_of_hypotheses
import Theorems.hex_9a.hex_64.Thm_GlobalTheory_T_semipositive_iff_plurisubharmonic
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.TiesOnObj
namespace GlobalTheory.TiesOnObj
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ A T _ _ => TieDeg T ∧ TieM T A ∧ TieAr A := by
  intro h2 hH D O hC hf A T H h
  exact ⟨GlobalTheory.T.height_degree_of_hypotheses h2 hH D O hC hf A T H h, fun B hB u s hu hs =>
    ⟨GlobalTheory.T.geometric_degree_as_integral h2 hH D O hC hf A T H h B hB u s hu hs, fun hd hsm =>
      ⟨GlobalTheory.T.arithmetic_self_intersection_formula h2 hH D O hC hf A T H h B hB u s hu hs hd hsm, GlobalTheory.T.semipositive_iff_plurisubharmonic h2 hH D O hC hf A T H h B hB u s hu hs hd hsm⟩⟩,
    GlobalTheory.T.arithmetic_degree_of_known_theorems h2 hH D O hC hf A T H h⟩
end GlobalTheory.TiesOnObj
