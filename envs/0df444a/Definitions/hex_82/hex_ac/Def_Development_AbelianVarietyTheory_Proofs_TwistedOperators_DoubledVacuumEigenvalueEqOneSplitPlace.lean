-- Prove2me | Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledVacuumEigenvalueEqOneSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubledVacuumEigenvalueEqOneSplitPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:00.534428+00:00
-- url     : https://prove2.me/theorems/82acd31d-b621-5dc2-86f7-2b50a6e65ef6
-- title:
--   Doubled Vacuum Eigenvalue Eq One Split Place
-- statement:
--   Definitions and structural lemmas for Doubled Vacuum Eigenvalue Eq One Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoubledVacuumEigenvalueEqOneSplitPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_4f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalStabilizerDoubledVacuumEigenvalueEqOne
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
namespace GlobalTheory.DblVacSiegelAny
open GlobalTheory.DblVacSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.DblVacSiegelAny


