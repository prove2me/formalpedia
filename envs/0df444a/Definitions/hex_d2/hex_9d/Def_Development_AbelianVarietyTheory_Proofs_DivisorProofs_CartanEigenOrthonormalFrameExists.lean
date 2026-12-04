-- Prove2me | Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:16:45.222957+00:00
-- url     : https://prove2.me/theorems/d29d0b40-8299-5632-b272-24a7cabed432
-- title:
--   Cartan Eigen Orthonormal Frame Exists
-- statement:
--   Definitions and structural lemmas for Cartan Eigen Orthonormal Frame Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanEigenOrthonormalFrameExists.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.RealLift.HermitianFrameExistence
open Matrix
open scoped ComplexOrder
end GlobalTheory.RealLift.HermitianFrameExistence
namespace GlobalTheory.RealLift
open Matrix GlobalTheory.RealLift.HermitianFrameExistence
open scoped ComplexOrder
end GlobalTheory.RealLift


