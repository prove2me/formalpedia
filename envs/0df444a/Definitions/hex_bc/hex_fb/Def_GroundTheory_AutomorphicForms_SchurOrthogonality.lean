-- Prove2me | Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
-- name    : GroundTheory_AutomorphicForms_SchurOrthogonality
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:49.269829+00:00
-- url     : https://prove2.me/theorems/bcfb56bc-dc3b-4080-8af0-0120f3c5b521
-- title:
--   Schur Orthogonality
-- statement:
--   Definitions and structural lemmas for Schur Orthogonality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
namespace SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
section Descent
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}
variable [Z.Normal]
variable [TopologicalSpace G] [TopologicalSpace β]
variable [IsTopologicalGroup G] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Descent
section Coefficients
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def IsSquareIntegrable (π : Representation ℂ G V) : Prop :=
  (∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v) ∧
    ∀ (v : V) (φ : smoothVectors (Representation.dual π)),
      MemLp (fun q : G ⧸ Z => ‖(φ : Module.Dual ℂ V) (π q.out v)‖) 2 ν
def SameCentralCharacter (π : Representation ℂ G V) (σ : Representation ℂ G W) : Prop :=
  ∀ z ∈ Z, ∃ c : ℂ, (∀ v, π z v = c • v) ∧ ∀ w, σ z w = c • w
variable {Z ν}
def coeffProd (π : Representation ℂ G V) (σ : Representation ℂ G W) (v : V)
    (φ : Module.Dual ℂ V) (w : W) (ψ : Module.Dual ℂ W) (g : G) : ℂ :=
  φ (π g v) * ψ (σ g⁻¹ w)
end Coefficients
section Pairing
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def pairing (π : Representation ℂ G V) (σ : Representation ℂ G W) (v : V) (φ : Module.Dual ℂ V)
    (w : W) (ψ : Module.Dual ℂ W) : ℂ :=
  ∫ q : G ⧸ Z, coeffProd π σ v φ w ψ q.out ∂ν
variable {Z ν} {π : Representation ℂ G V} {σ : Representation ℂ G W}
  [ν.IsInvInvariant] (hπ : IsSquareIntegrable Z ν π) (hσ : IsSquareIntegrable Z ν σ)
  (hc : SameCentralCharacter Z π σ) (hπs : IsSmooth π) (hσs : IsSmooth σ)
end Pairing
section Intertwining
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
end Intertwining
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
end Main
section Hermitian
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
variable (Z ν π) in

def herm (φ₀ : Module.Dual ℂ V) (v w : V) : ℂ :=
  ∫ q : G ⧸ Z, φ₀ (π q.out v) * conj (φ₀ (π q.out w)) ∂ν
end Hermitian
section Theorems
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
open Classical in
variable (ν π) in

def formalDegree : ℝ :=
  if h : ∃ d : ℝ, 0 < d ∧ ∀ (v : V) (φ : smoothVectors (Representation.dual π)) (w : V)
      (ψ : smoothVectors (Representation.dual π)),
      ∫ q : G ⧸ Z, (φ : Module.Dual ℂ V) (π q.out v) * (ψ : Module.Dual ℂ V) (π q.out⁻¹ w) ∂ν =
        (d : ℂ)⁻¹ * ((φ : Module.Dual ℂ V) w * (ψ : Module.Dual ℂ V) v) then h.choose else 0
end Theorems
end SchurOrthogonality
end GroundTheory.Automorphic


