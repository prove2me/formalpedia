-- Prove2me | solution 1 for GlobalTheory.T.pow_one_series_p_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:52:38.972133+00:00
-- url     : https://prove2.me/submissions/3711b373-c94e-4f61-9734-f10c5719c9e3

import Mathlib
import Definitions.hex_1d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormula
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pow_one_series_in_p
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), ∃ g : PS R 2 d, AxOne g ∧ pow1 B p = ev (n := 2) ![ptPow R d p 0, pt R d 1] g ∧ bil g 1 1 = am B p := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.pow_one_series_in_p | exact GlobalTheory.CompanionTheory.Ar.Conj.pow_one_series_in_p | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.pow_one_series_in_p <;> assumption)
end _root_.GlobalTheory.T
