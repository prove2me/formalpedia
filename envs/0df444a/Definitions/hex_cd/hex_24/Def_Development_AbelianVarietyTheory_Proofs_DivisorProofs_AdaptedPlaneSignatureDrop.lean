-- Prove2me | Definitions.hex_cd.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSignatureDrop
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSignatureDrop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:09.677041+00:00
-- url     : https://prove2.me/theorems/cd24bba5-f950-58c0-9a82-6680781e479b
-- title:
--   Adapted Plane Signature Drop
-- statement:
--   Definitions and structural lemmas for Adapted Plane Signature Drop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSignatureDrop.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.SkewComplementSig
open Matrix
end GlobalTheory.SkewComplementSig


