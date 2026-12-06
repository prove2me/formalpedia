-- Prove2me | solution 2 for GlobalTheory.FlagAnti.formDeg_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:32.86841+00:00
-- url     : https://prove2.me/submissions/3136822f-ca5d-4195-9648-9aa969be217a

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_FlagAnti_weight_volExp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagAnti
theorem _root_.solution {ω : FormPol ι N} {k : ℕ} (hω : ω.IsHomogeneous k) (hk : k ≠ dimFl ι N) :
    formDeg ω = 0 := by
  have hv : Finsupp.degree (volExp : (ι × Fin N × Fin N) →₀ ℕ) = dimFl ι N := by
    rw [Finsupp.degree_eq_weight_one]; exact weight_volExp
  rw [formDeg, hω.coeff_eq_zero (fun h => hk (h.symm.trans hv)), zero_div]
end GlobalTheory.FlagAnti
