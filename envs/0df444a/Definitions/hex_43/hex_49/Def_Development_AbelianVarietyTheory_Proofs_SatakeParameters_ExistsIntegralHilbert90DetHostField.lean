-- Prove2me | Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T16:42:11.700667+00:00
-- url     : https://prove2.me/theorems/43491162-b159-516f-b780-15c33b26e8c7
-- title:
--   Exists Integral Hilbert90 Det Host Field
-- statement:
--   Definitions and structural lemmas for Exists Integral Hilbert90 Det Host Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralHilbert90DetHostField.lean

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryOneFiniteAdelicOfDetNormOne
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TwU.IntegralHilbert90
open GlobalTheory.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def evP (P : HeightOneSpectrum (𝓞 E)) : FiniteAdeleRing (𝓞 E) E →+* P.adicCompletion E where
  toFun z := z P
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
variable [StarRing E]
end GlobalTheory.TwU.IntegralHilbert90


