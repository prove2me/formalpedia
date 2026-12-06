-- Prove2me | Definitions.hex_4f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorNormalisesSchroedingerOperator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorNormalisesSchroedingerOperator
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:17:36.116718+00:00
-- url     : https://prove2.me/theorems/4f1574e7-dc4f-5efb-b93d-dfc561b7d379
-- title:
--   Local Weil Operator Normalises Schroedinger Operator
-- statement:
--   Definitions and structural lemmas for Local Weil Operator Normalises Schroedinger Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorNormalisesSchroedingerOperator.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftVOneMul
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
namespace GlobalTheory.InertLocModel
end GlobalTheory.InertLocModel


