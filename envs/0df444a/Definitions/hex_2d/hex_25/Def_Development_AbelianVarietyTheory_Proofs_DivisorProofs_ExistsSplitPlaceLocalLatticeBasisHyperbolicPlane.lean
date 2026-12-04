-- Prove2me | Definitions.hex_2d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceLocalLatticeBasisHyperbolicPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceLocalLatticeBasisHyperbolicPlane
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:39.545206+00:00
-- url     : https://prove2.me/theorems/2d25c258-f0ff-53df-ae29-ddd72846d89b
-- title:
--   Exists Split Place Local Lattice Basis Hyperbolic Plane
-- statement:
--   Definitions and structural lemmas for Exists Split Place Local Lattice Basis Hyperbolic Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceLocalLatticeBasisHyperbolicPlane.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
namespace GlobalTheory.PlaneSkewBasis
open GlobalTheory.AdelicU GlobalTheory.PlaneBasis
end GlobalTheory.PlaneSkewBasis


