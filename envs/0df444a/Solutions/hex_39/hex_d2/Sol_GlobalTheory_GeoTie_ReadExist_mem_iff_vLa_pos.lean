-- Prove2me | solution 1 for GlobalTheory.GeoTie.ReadExist.mem_iff_vLa_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:51.138586+00:00
-- url     : https://prove2.me/submissions/11b1f25f-64c2-4246-bdbd-c642c72fc346

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_23.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUTestNontrivial
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
import Definitions.hex_a2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrReadingInCpOfFiniteResidue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.ReadExist
namespace GlobalTheory.GeoTie.ReadExist
theorem _root_.solution {F : Type} [Field F] [NumberField F] (la : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F)
    (hx : (x : F) ≠ 0) : x ∈ la.asIdeal ↔ 0 < vLa la (x : F) := by
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
  have h0 : la.valuation F (x : F) ≠ 0 := (la.valuation F).ne_zero_iff.2 hx
  have e := WithZero.log_lt_log h0 one_ne_zero
  rw [WithZero.log_one] at e
  change _ ↔ 0 < -WithZero.log (la.valuation F (x : F))
  rw [← e]
  omega
end GlobalTheory.GeoTie.ReadExist
