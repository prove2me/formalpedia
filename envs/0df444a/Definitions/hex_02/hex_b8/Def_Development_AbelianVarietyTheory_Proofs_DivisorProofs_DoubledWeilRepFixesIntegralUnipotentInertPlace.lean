-- Prove2me | Definitions.hex_02.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesIntegralUnipotentInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesIntegralUnipotentInertPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:30:51.842304+00:00
-- url     : https://prove2.me/theorems/02b87fda-80c5-55c0-9d3b-dc7bd73e51fc
-- title:
--   Doubled Weil Rep Fixes Integral Unipotent Inert Place
-- statement:
--   Definitions and structural lemmas for Doubled Weil Rep Fixes Integral Unipotent Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilRepFixesIntegralUnipotentInertPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_01.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepFixesVacuumTensorSiegelParabolicInStatement
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilInertPlaceVacuumEigenfunctionStatement
import Definitions.hex_ff.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnipotentRadicalConjToSquareInertPlaceStatement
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
namespace GlobalTheory.NabFix
end GlobalTheory.NabFix
end


