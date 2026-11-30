-- Prove2me | Definitions.hex_41.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArithmeticCovolumeFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArithmeticCovolumeFinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-25T02:53:06.074085+00:00
-- url     : https://prove2.me/theorems/415c5e60-cee1-495c-9218-ca7501e9685c
-- title:
--   PArithmetic Covolume Finite
-- statement:
--   Definitions and structural lemmas for PArithmetic Covolume Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArithmeticCovolumeFinite.lean

import Mathlib
import Definitions.hex_c8.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory
open scoped Pointwise ComplexOrder ENNReal
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


