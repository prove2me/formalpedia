-- Prove2me | Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:42.045114+00:00
-- url     : https://prove2.me/theorems/1d49ea1c-8a82-520b-acf2-bd44ac10216b
-- title:
--   Hypotheses X
-- statement:
--   Definitions and structural lemmas for Hypotheses X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HypothesesX.lean

import Mathlib
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_67.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CovTop
structure HypothesesX : Prop where

  ks : GlobalTheory.Published.ToroidalForFanKS

  lie : GlobalTheory.Published.SemiAbelianLieSeminegative

  green : GlobalTheory.Published.GreenCuspidal

  sep : GlobalTheory.Published.PointSeparationPair

  fsch : GlobalTheory.Published.FubiniStudyChowHeight
example (h : HypothesesX) : GlobalTheory.Published.PointSeparationPair ∧ GlobalTheory.Published.GreenCuspidal := ⟨h.sep, h.green⟩
end GlobalTheory.CovTop


