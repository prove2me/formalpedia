-- Prove2me | Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
-- name    : GroundTheory_AutomorphicForms_GL2_GJFELeviConv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:11:33.951696+00:00
-- url     : https://prove2.me/theorems/2704154e-5a94-5d53-a26a-33efe6048356
-- title:
--   GJFELevi Conv
-- statement:
--   Definitions and structural lemmas for GJFELevi Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
section OneBlock
variable {m : ℕ}
variable (m) in

def centralSat (C : Set (GL (Fin m) F)) : Set (GL (Fin m) F) :=
  {g | ∃ j : ℤ, centralUnif F m ^ j * g ∈ C}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
end OneBlock
section Scalars
variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
variable [TopologicalSpace G] [IsTopologicalGroup G]
end Scalars
section Multi
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
  {H : Type*} [Group H] {W : Type*} [AddCommGroup W] [Module ℂ W]
def multiA (ρ : Representation ℂ ((∀ i, GL (Fin (d i)) F) × H) W)
    (Ψ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F → ℂ) (w : W) (ℓ : Module.Dual ℂ W) (s : ℂ)
    (x : ∀ i, GL (Fin (d i)) F) : ℂ :=
  (∏ i, Ψ i (x i : Matrix (Fin (d i)) (Fin (d i)) F) * detPow (x i) s) * ℓ (ρ (x, 1) w)
def multiB (ρ : Representation ℂ ((∀ i, GL (Fin (d i)) F) × H) W)
    (Ψ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F → ℂ) (w : W) (ℓ : Module.Dual ℂ W) (s : ℂ)
    (x : ∀ i, GL (Fin (d i)) F) : ℂ :=
  (∏ i, Ψ i (x i : Matrix (Fin (d i)) (Fin (d i)) F) * detPow (x i) ((d i : ℂ) - s)) *
    ℓ (ρ (x⁻¹, 1) w)
variable [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
end Multi
end GodementJacquet
end GroundTheory.Automorphic


