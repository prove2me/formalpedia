-- Prove2me | Definitions.hex_ee.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceLocalHeisenbergEndomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceLocalHeisenbergEndomorphism
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:13:12.002742+00:00
-- url     : https://prove2.me/theorems/ee81e258-427b-5131-80eb-0159d857cc0c
-- title:
--   Exists Inert Place Local Heisenberg Endomorphism
-- statement:
--   Definitions and structural lemmas for Exists Inert Place Local Heisenberg Endomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceLocalHeisenbergEndomorphism.lean

import Mathlib
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open scoped GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.InertRho
end GlobalTheory.InertRho
end


