-- Prove2me | Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:27:55.6115+00:00
-- url     : https://prove2.me/theorems/8b77e321-3ba3-464e-bc89-a38e0893766a
-- title:
--   Exists Add Equiv Field
-- statement:
--   Definitions and structural lemmas for Exists Add Equiv Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsAddEquivField.lean

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
namespace GlobalTheory.OverResidue
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)}
end GlobalTheory.OverResidue


