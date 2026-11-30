-- Prove2me | solution 1 for GlobalTheory.TSetFinCong.IntM.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:57.109221+00:00
-- url     : https://prove2.me/submissions/7335baf1-0c6e-4e8e-8663-688e0ce0c6fa

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
noncomputable section
open GlobalTheory GlobalTheory.TSetFinCong
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
namespace GlobalTheory.TSetFinCong
namespace IntM
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) (v.adicCompletion F)} (hA : IntM A) (hB : IntM B) : IntM (A + B) :=
  fun i j => (Valuation.map_add _ _ _).trans (max_le (hA i j) (hB i j))
end IntM
end GlobalTheory.TSetFinCong
