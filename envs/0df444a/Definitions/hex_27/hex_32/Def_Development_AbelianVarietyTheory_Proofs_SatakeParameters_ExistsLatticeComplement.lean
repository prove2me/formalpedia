-- Prove2me | Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:43.313897+00:00
-- url     : https://prove2.me/theorems/2732f6e1-36cf-4d82-94a6-13f33a97891e
-- title:
--   Exists Lattice Complement
-- statement:
--   Definitions and structural lemmas for Exists Lattice Complement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLatticeComplement.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LatticeComplement
open Formalism.MainNotions.N Polynomial Matrix
variable {Γ : Type} [Group Γ]
end GlobalTheory.LatticeComplement
end


