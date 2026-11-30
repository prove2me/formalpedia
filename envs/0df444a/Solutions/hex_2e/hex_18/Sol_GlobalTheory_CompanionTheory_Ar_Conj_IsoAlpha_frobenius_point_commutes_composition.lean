-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha.frobenius_point_commutes_composition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:46:05.102133+00:00
-- url     : https://prove2.me/submissions/2d25ba65-a3dd-4aee-a959-678779d95dbe

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Theorems.hex_7f.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_comp1_point_power_expand
import Theorems.hex_57.hex_de.Thm_GlobalTheory_T_power_series_pow_p_frobenius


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
variable {R : Type} [CommRing R] {d : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP R p]
namespace GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
theorem _root_.solution {φ : Pt R 1 d} (hφ : ∀ i, constantCoeff (φ i) = 0) :
    comp1 (ptPow R d p (0 : Fin 1)) φ = comp1 (frobPt p φ) (ptPow R d p (0 : Fin 1)) := by
  rw [comp1_point_power_expand p φ hφ]
  funext i
  rw [GlobalTheory.T.power_series_pow_p_frobenius R p d 1 (φ i)]
  change _ = ev ![ptPow R d p (0 : Fin 1)] (frobPt p φ i)
  congr 1
  funext j
  fin_cases j
  rfl
end GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
