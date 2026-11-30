-- Prove2me | Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
-- name    : GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:54.593289+00:00
-- url     : https://prove2.me/theorems/4f68abd1-cdbc-4090-8e29-d59b9ce388eb
-- title:
--   GJLocal FECoeff
-- statement:
--   Definitions and structural lemmas for GJLocal FECoeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
section Fourier
variable [MeasurableSpace F] [BorelSpace F]
variable (F n) in

def mulMulEntries (a b : GL (Fin n) F) : (Fin n × Fin n → F) ≃ₗ[F] (Fin n × Fin n → F) :=
  (entries F n).symm.trans (((Units.mulLeftLinearEquiv F _ a).trans
    (Units.mulRightLinearEquiv F b)).trans (entries F n))
end Fourier
section Decomposition
variable {α : Type*} [LinearOrder α] {β : Fin n → α} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
end Decomposition
section Reduction
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
end Reduction
end GodementJacquet
end GroundTheory.Automorphic


