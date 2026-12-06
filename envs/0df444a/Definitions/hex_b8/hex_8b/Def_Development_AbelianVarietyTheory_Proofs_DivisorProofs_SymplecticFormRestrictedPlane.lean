-- Prove2me | Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:34:26.021995+00:00
-- url     : https://prove2.me/theorems/b88bb35b-1de3-50e9-b0a0-9e87628063af
-- title:
--   Symplectic Form Restricted Plane
-- statement:
--   Definitions and structural lemmas for Symplectic Form Restricted Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticFormRestrictedPlane.lean

import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.MixedLagrGram
end GlobalTheory.MixedLagrGram


