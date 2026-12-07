-- Prove2me | Definitions.hex_7d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:11:45.211096+00:00
-- url     : https://prove2.me/theorems/7dc14e96-6e83-5cae-b34e-1ba93c53d0e9
-- title:
--   Unitary Maximal Compact Local Conj
-- statement:
--   Definitions and structural lemmas for Unitary Maximal Compact Local Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMaximalCompactLocalConj.lean

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_11.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalWittBasisStatement
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCentreMemStandardParabolic
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterAtSlotElementStatement
import Definitions.hex_41.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LanglandsLemmaUnitaryLocalStatement
import Definitions.hex_51.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
end


