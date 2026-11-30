-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:49.285307+00:00
-- url     : https://prove2.me/submissions/7972fa8e-2787-49d6-92c1-6d50065eeecc

import Definitions.hex_db.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_PlaneGramTheoremOfLemmas
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
import Definitions.hex_76.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_UnitLevelOne
import Definitions.hex_75.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpan
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Theorems.hex_e3.hex_d5.Thm_Formalism_MainNotions_PlaneGram_Br_plane_gram_of_theorem_at
import Theorems.hex_a0.hex_76.Thm_Formalism_MainNotions_PlaneGram_brDER
import Theorems.hex_a8.hex_48.Thm_Formalism_MainNotions_PlaneGram_brDIG
import Theorems.hex_b0.hex_b6.Thm_Formalism_MainNotions_PlaneGram_brPROJ
import Theorems.hex_3a.hex_1d.Thm_Formalism_MainNotions_PlaneGram_brSPAN
import Theorems.hex_cb.hex_ff.Thm_Formalism_MainNotions_PlaneGram_plane_gram_theorem_of_five_lemmas
import Theorems.hex_e7.hex_e9.Thm_Formalism_MainNotions_PlaneGram_second_valuation_of_admitted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (D : Formalism.BasicNotions.D7) {CH : ℝ} (hCH : 26 ≤ CH) : Formalism.MainNotions.PlaneGramData.Stmt D CH 2 24 60 := by
  intro p O _ _ _ _ hSet hAdm
  obtain ⟨⟨S⟩, n', hG⟩ := hSet
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := hAdm
  exact Br.plane_gram_of_theorem_at S hG
    (plane_gram_theorem_of_five_lemmas le_rfl (second_valuation_of_admitted h2) (brSPAN S h3) (brPROJ S h4) (brDIG D S hG h5)
      (brDER S h6)) hCH
end Formalism.MainNotions.PlaneGram
