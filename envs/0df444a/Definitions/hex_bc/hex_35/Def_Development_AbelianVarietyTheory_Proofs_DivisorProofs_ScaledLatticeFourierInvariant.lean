-- Prove2me | Definitions.hex_bc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeFourierInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeFourierInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:05.102196+00:00
-- url     : https://prove2.me/theorems/bc357a2d-f4da-5a6c-84b0-3bb8ffa3b0bd
-- title:
--   Scaled Lattice Fourier Invariant
-- statement:
--   Definitions and structural lemmas for Scaled Lattice Fourier Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledLatticeFourierInvariant.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_44.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeCharacterTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
namespace GlobalTheory.SchrCharPure
end GlobalTheory.SchrCharPure


