-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.rkAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:09.291639+00:00
-- url     : https://prove2.me/submissions/34c07660-eff6-40bf-b5bd-5499cba54198

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_ad.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_segLat
import Theorems.hex_04.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_kf_kept_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ) : RkAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w _ _ _ j
  exact finrank_segLat _ _ _ _ _ _ (kf_kept_finite _ _ _ _)
end Formalism.MainNotions.ColumnSystems.Pf
