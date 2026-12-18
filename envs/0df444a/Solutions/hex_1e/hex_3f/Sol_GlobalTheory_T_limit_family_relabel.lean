-- Prove2me | solution 1 for GlobalTheory.T.limit_family_relabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:30:48.886397+00:00
-- url     : https://prove2.me/submissions/7692b02e-8f38-4797-8854-007d83a6feaf

import Mathlib
import Definitions.hex_4c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabel
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_53.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabelStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_9f.hex_d3.Thm_GlobalTheory_Mean4O_RelabelObj_relabel_onObj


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ _ _ _ => ∀ Φ : ℝ → Fn O.Y, LimFam Φ → Relabel Φ := by
  first | exact @GlobalTheory.Mean4O.RelabelObj.relabel_onObj | exact GlobalTheory.Mean4O.RelabelObj.relabel_onObj | (intros; apply GlobalTheory.Mean4O.RelabelObj.relabel_onObj <;> assumption)
end _root_.GlobalTheory.T
