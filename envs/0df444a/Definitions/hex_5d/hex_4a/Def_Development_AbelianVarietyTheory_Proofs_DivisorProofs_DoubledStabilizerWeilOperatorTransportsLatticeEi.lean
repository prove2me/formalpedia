-- Prove2me | Definitions.hex_5d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledStabilizerWeilOperatorTransportsLatticeEi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledStabilizerWeilOperatorTransportsLatticeEi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:55.254165+00:00
-- url     : https://prove2.me/theorems/5d4a8787-cc30-53b6-8755-2a0355e1e8f6
-- title:
--   Doubled Stabilizer Weil Operator Transports Lattice Ei
-- statement:
--   Definitions and structural lemmas for Doubled Stabilizer Weil Operator Transports Lattice Ei, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledStabilizerWeilOperatorTransportsLatticeEi.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocal
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserRightPreservesVacuu
import Definitions.hex_af.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserLeftPreservesVacuum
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
namespace GlobalTheory.DblVacTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.DblVacTransport
end


