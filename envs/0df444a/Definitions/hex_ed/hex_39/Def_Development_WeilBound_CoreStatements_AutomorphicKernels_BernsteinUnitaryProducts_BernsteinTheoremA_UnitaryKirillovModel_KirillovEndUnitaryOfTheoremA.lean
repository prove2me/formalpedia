-- Prove2me | Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:27:19.308307+00:00
-- url     : https://prove2.me/theorems/ed397661-3ef4-583c-9210-a358825f742f
-- title:
--   Kirillov End Unitary Of Theorem A
-- statement:
--   Definitions and structural lemmas for Kirillov End Unitary Of Theorem A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/UnitaryKirillovModel/KirillovEndUnitaryOfTheoremA.lean

import Mathlib
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
namespace PositivityTheory.PfBern.Unit
section General
variable {G : Type} [Group G] [TopologicalSpace G]
def conjFn (g : G) (f : G → ℂ) : G → ℂ := fun x => f (g⁻¹ * x * g)
variable (G) in

abbrev testFn : Submodule ℂ (G → ℂ) := locallyConstantCompactSupport G ℂ ℂ
variable (G) in

def PInvIsGInv (P : Subgroup G) : Prop :=
  ∀ D : (G → ℂ) →ₗ[ℂ] ℂ, (∀ p ∈ P, ∀ f ∈ testFn G, D (conjFn p f) = D f) →
    ∀ (g : G), ∀ f ∈ testFn G, D (conjFn g f) = D f
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def HasTraceDistr (ρ : Representation ℂ G V) : Prop :=
  ∃ D : Module.End ℂ V →ₗ[ℂ] (G → ℂ) →ₗ[ℂ] ℂ,
    (∀ (g : G) (S : Module.End ℂ V), ∀ f ∈ testFn G, D (ρ g⁻¹ * S * ρ g) f = D S (conjFn g f)) ∧
    (∀ S : Module.End ℂ V, (∀ f ∈ testFn G, D S f = 0) → S = 0)
def EndPScalar (P : Subgroup G) (ρ : Representation ℂ G V) : Prop :=
  ∀ T : Module.End ℂ V, (∀ p ∈ P, T * ρ p = ρ p * T) → ∃ c : ℂ, ∀ v, T v = c • v
abbrev Sesq (V : Type) [AddCommGroup V] [Module ℂ V] : Type := V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ
def HasFormTraceDistr (ρ : Representation ℂ G V) : Prop :=
  ∃ D : Sesq V →ₗ[ℂ] (G → ℂ) →ₗ[ℂ] ℂ,
    (∀ (g : G) (B : Sesq V), ∀ f ∈ testFn G, D ((B ∘ₗ ρ g).compl₂ (ρ g)) f = D B (conjFn g f)) ∧
    (∀ B : Sesq V, (∀ f ∈ testFn G, D B f = 0) → B = 0)
def InvFormScalar (ρ : Representation ℂ G V) (B₀ : Sesq V) : Prop :=
  ∀ B : Sesq V, (∀ g v w, B (ρ g v) (ρ g w) = B v w) → ∃ c : ℂ, B = c • B₀
def PFormScalar (P : Subgroup G) (ρ : Representation ℂ G V) (B₀ : Sesq V) : Prop :=
  ∀ B : Sesq V, (∀ p ∈ P, ∀ v w, B (ρ p v) (ρ p w) = B v w) → ∃ c : ℂ, B = c • B₀
end General
section GeneralLinearIntegers
def TheoremA (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop := ∀ n : ℕ, PInvIsGInv (GL (Fin (n + 1)) k) (GlobalTheory.BZMir.Mir k n)
def TraceDistrGL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (n + 1)) k) V),
    GroundTheory.Automorphic.IsAdmissible π → π.IsIrreducible → HasTraceDistr π
def KirillovEnd (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (n + 1)) k) V),
    GroundTheory.Automorphic.IsAdmissible π → π.IsIrreducible → EndPScalar (GlobalTheory.BZMir.Mir k n) π
def FormTraceDistrGL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (n + 1)) k) V),
    GroundTheory.Automorphic.IsAdmissible π → π.IsIrreducible → (∃ B₀ : Sesq V, (∀ v w, B₀ w v = starRingEnd ℂ (B₀ v w)) ∧
      (∀ v, v ≠ 0 → 0 < (B₀ v v).re) ∧ ∀ g v w, B₀ (π g v) (π g w) = B₀ v w) → HasFormTraceDistr π
def FormSchurGL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (n + 1)) k) V)
    (B₀ : Sesq V), GroundTheory.Automorphic.IsAdmissible π → π.IsIrreducible → (∀ v w, B₀ w v = starRingEnd ℂ (B₀ v w)) →
    (∀ v, v ≠ 0 → 0 < (B₀ v v).re) → (∀ g v w, B₀ (π g v) (π g w) = B₀ v w) → InvFormScalar π B₀
def KirillovForm (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (n + 1)) k) V)
    (B₀ : Sesq V), GroundTheory.Automorphic.IsAdmissible π → π.IsIrreducible → (∀ v w, B₀ w v = starRingEnd ℂ (B₀ v w)) →
    (∀ v, v ≠ 0 → 0 < (B₀ v v).re) → (∀ g v w, B₀ (π g v) (π g w) = B₀ v w) → PFormScalar (GlobalTheory.BZMir.Mir k n) π B₀
end GeneralLinearIntegers
end PositivityTheory.PfBern.Unit


