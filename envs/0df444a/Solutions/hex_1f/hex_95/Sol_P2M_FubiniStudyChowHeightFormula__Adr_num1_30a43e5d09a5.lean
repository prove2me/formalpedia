-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_num1_30a43e5d09a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:21:27.599887+00:00
-- url     : https://prove2.me/submissions/a937b40a-df30-48f6-a944-d8e8f1bcc49c

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
import Theorems.hex_17.hex_b1.Thm_P2M_FubiniStudyChowHeightFormula__Adr_choose_fac_da42df01453e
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
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries
variable {B : Type} [CommRing B]
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (m n : ℕ) {K : ℕ} (hK : K ≠ 0) :
    m.uniformBell K * n.uniformBell K * (m * K + n * K).choose (m * K) =
      (m + n).choose m * (m + n).uniformBell K := by
  have hm := Nat.uniformBell_mul_eq m hK
  have hn := Nat.uniformBell_mul_eq n hK
  have hmn := Nat.uniformBell_mul_eq (m + n) hK
  have c1 := choose_fac (m * K) (n * K)
  have c2 := choose_fac m n
  have hpos : 0 < K.factorial ^ (m + n) * m.factorial * n.factorial := by positivity
  have e1 : m.uniformBell K * n.uniformBell K * (m * K + n * K).choose (m * K) *
      (K.factorial ^ (m + n) * m.factorial * n.factorial) = (m * K + n * K).factorial := by
    rw [← c1, ← hm, ← hn]
    ring
  have e2 : (m + n).choose m * (m + n).uniformBell K *
      (K.factorial ^ (m + n) * m.factorial * n.factorial) = (m * K + n * K).factorial := by
    rw [← add_mul, ← hmn, ← c2]
    ring
  exact Nat.eq_of_mul_eq_mul_right hpos (e1.trans e2.symm)
end FubiniStudyChowHeightFormula₂.Adr
