-- Prove2me | Definitions.hex_fc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfSkewUnipotentMemDoubledLatticeStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfSkewUnipotentMemDoubledLatticeStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:43:23.670381+00:00
-- url     : https://prove2.me/theorems/fc1b7882-1303-5887-83c8-2468d982dc13
-- title:
--   Half Skew Unipotent Mem Doubled Lattice Stabilizer
-- statement:
--   Definitions and structural lemmas for Half Skew Unipotent Mem Doubled Lattice Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HalfSkewUnipotentMemDoubledLatticeStabilizer.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellFactorisationDoubledUnitaryGroup
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumLatticeStabilizerBigCellFactorizati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.DblVacUnip
open Matrix GlobalTheory.DblVac GlobalTheory.BigCell GlobalTheory.DblVacFactor
section Abstract
variable {R : Type} [CommRing R] {β : Type} [Fintype β] [DecidableEq β] [Invertible (2 : R)]
end Abstract
end GlobalTheory.DblVacUnip


