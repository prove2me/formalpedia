-- Prove2me | Definitions.hex_e2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAdelicUnitaryPointOfLocalMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAdelicUnitaryPointOfLocalMatrix
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:18:59.54716+00:00
-- url     : https://prove2.me/theorems/e25033e0-992a-58a8-b28e-24fae8936d01
-- title:
--   Supported Adelic Unitary Point Of Local Matrix
-- statement:
--   Definitions and structural lemmas for Supported Adelic Unitary Point Of Local Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportedAdelicUnitaryPointOfLocalMatrix.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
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
namespace GlobalTheory.InertLocFrame
end GlobalTheory.InertLocFrame


