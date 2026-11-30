-- Prove2me | Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
-- name    : Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:41:41.153735+00:00
-- url     : https://prove2.me/theorems/3874ec50-9616-527e-8e86-84c787dd22cb
-- title:
--   Petersson Hilbert Space
-- statement:
--   Definitions and structural lemmas for Petersson Hilbert Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PeterssonHilbertSpace.lean

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult
open scoped TensorProduct ContDiff InnerProductSpace
namespace Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure IsHermPos {N : Type} [AddCommGroup N] [Module ℂ N] (C : Submodule ℂ N) (ip : N → N → ℂ) : Prop where
  fd : FiniteDimensional ℂ C
  add : ∀ x x' y : C, ip ((x : N) + x') y = ip x y + ip x' y
  smul : ∀ (s : ℂ) (x y : C), ip (s • (x : N)) y = starRingEnd ℂ s * ip x y
  herm : ∀ x y : C, starRingEnd ℂ (ip x y) = ip y x
  pos : ∀ x : C, x ≠ 0 → 0 < (ip x x).re
section Gen
variable {N : Type} [AddCommGroup N] [Module ℂ N] {C : Submodule ℂ N} {ip : N → N → ℂ}
end Gen
section MultSec
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
def PetPos (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  ∀ F : GA D V → ℂ, Continuous F → (∀ γ ∈ GQ V, ∀ g, F (γ * g) = F g) → F ≠ 0 →
    IntegrableOn (fun g => ‖F g‖ ^ 2) 𝓕 μ → 0 < ∫ g in 𝓕, ‖F g‖ ^ 2 ∂μ
def SmNonzero (M : DSModel V S) : Prop := ∀ τ, ∃ w : M.sm τ, w ≠ 0
variable (M : DSModel V S) (μ : Measure (GA D V)) (𝓕 : Set (GA D V))
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (J : Set (GA D V)) (χ : GA D V → ℂ)
def ipMT' (M : DSModel V S) (μ : Measure (GA D V)) (𝓕 : Set (GA D V))
    (x y : (⨂[ℂ] τ, M.sm τ) →ₗ[ℂ] (GA D V → ℂ)) : ℂ :=
  ipM M μ 𝓕 (PiTensorProduct.lift.symm x) (PiTensorProduct.lift.symm y)
end MultSec
end Formalism.IndefR.PeterssonHilbertSpace
end


