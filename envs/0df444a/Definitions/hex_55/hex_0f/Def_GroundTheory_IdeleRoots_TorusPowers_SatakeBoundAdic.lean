-- Prove2me | Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
-- name    : GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:47:09.547204+00:00
-- url     : https://prove2.me/theorems/550fc8ab-f6ba-5833-abb6-0f81799798b8
-- title:
--   Satake Bound Adic
-- statement:
--   Definitions and structural lemmas for Satake Bound Adic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundAdic.lean

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.BlockD
namespace SatakeBound
open HeckeCharacterZeroLocus.ThmBIn IsDedekindDomain NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa
  Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
variable {w}
def diagU {n : ℕ} (a : (w.adicCompletion K)ˣ) (d : Fin n → ℤ) : GL (Fin n) (w.adicCompletion K) :=
  diagGL (w.adicCompletion K) n fun i => a ^ d i
end SatakeBound
end GroundTheory.BlockD


