-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.ev_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:35.583552+00:00
-- url     : https://prove2.me/submissions/59109ca1-7c67-4c23-a938-e24ad2c85b1f

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_NonDegSquare_sb_zero
import Theorems.hex_5f.hex_74.Thm_GlobalTheory_NonDegSquare_zc_inj
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_RowLawSquare_hasSubst_sb
import Theorems.hex_19.hex_10.Thm_GlobalTheory_RowLawSquare_sb_pt
import Theorems.hex_0c.hex_4d.Thm_GlobalTheory_RowLawSquare_zc1
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt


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
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] {σ τ : Type} {dd : ℕ}
namespace GlobalTheory.NonDegSquare
theorem _root_.solution {n : ℕ} (col : Fin 2) {a : Pt C n dd} (ha : Zc a) (b : MvPowerSeries (Fin 2 × Fin dd) C) :
    ev ![a] (subst (inj col (pt C dd (0 : Fin 1))) b) = subst (inj col a) b := by
  have h := zc1 ha
  show subst _ _ = _
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (zc_inj col (zc_pt _))) (hasSubst_sb h)]
  congr 1
  funext x
  unfold inj
  split_ifs
  · exact sb_pt h 0 x.2
  · exact sb_zero h
end GlobalTheory.NonDegSquare
