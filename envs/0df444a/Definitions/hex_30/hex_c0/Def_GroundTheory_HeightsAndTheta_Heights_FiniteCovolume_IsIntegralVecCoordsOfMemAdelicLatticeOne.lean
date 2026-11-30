-- Prove2me | Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:14.679129+00:00
-- url     : https://prove2.me/theorems/30c040bd-5a44-5d0a-b662-530ea4fc6531
-- title:
--   Is Integral Vec Coords Of Mem Adelic Lattice One
-- statement:
--   Definitions and structural lemmas for Is Integral Vec Coords Of Mem Adelic Lattice One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
section Pairing
variable (H : Matrix ι ι E)
def pairE (x y : ι → K ⊗[K] E) : E := Algebra.TensorProduct.lid K E (hermPair K H K x y)
variable {H}
end Pairing
section Nondegenerate
variable {H : Matrix ι ι E}
end Nondegenerate
section Integrality
variable (H : Matrix ι ι E)
end Integrality
section Bounds
variable {H : Matrix ι ι E}
end Bounds
end GroundTheory.Heights₂.Heights.FiniteCovolume


