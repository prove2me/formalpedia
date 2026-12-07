-- Prove2me | Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumLatticeStabilizerPreservesDoubledSp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumLatticeStabilizerPreservesDoubledSp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:57.313995+00:00
-- url     : https://prove2.me/theorems/e9e94949-d0ff-5352-b217-f4d022e888f2
-- title:
--   Doubled Vacuum Lattice Stabilizer Preserves Doubled Sp
-- statement:
--   Definitions and structural lemmas for Doubled Vacuum Lattice Stabilizer Preserves Doubled Sp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledVacuumLatticeStabilizerPreservesDoubledSp.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromColsMemLatDbl
import Definitions.hex_8e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertSphericalStabilizerPreservesLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.DblVacEigen
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.DblVacStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.DblVacStab


