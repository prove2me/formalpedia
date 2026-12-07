-- Prove2me | Definitions.hex_ee.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBaseChangeSq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBaseChangeSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:34.293028+00:00
-- url     : https://prove2.me/theorems/eeaa328f-50e8-5994-9536-c2afd5b9d133
-- title:
--   Idele Module Base Change Sq
-- statement:
--   Definitions and structural lemmas for Idele Module Base Change Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleModuleBaseChangeSq.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.MdBase
section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange MeasureTheory.Measure
open scoped ENNReal NNReal NumberField.AdeleRing
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end
section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
  PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
end
end GlobalTheory.CompanionTheory.SW.MdBase


