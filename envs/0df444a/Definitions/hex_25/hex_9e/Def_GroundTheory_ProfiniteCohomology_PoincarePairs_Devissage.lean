-- Prove2me | Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
-- name    : GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:10:33.03315+00:00
-- url     : https://prove2.me/theorems/259e9cb0-6a7f-5a5d-8701-9ddd04c4ced4
-- title:
--   Devissage
-- statement:
--   Definitions and structural lemmas for Devissage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
section Sequence
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]
omit [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] in

instance isDiscreteRep_map_resFunctor_X₁ {K : Type u} [Group K] [TopologicalSpace K]
    (ψ : K →ₜ* G) :
    IsDiscreteRep (S.map (Rep.resFunctor ψ.toMonoidHom)).X₁ :=
  IsDiscreteRep.res (continuous_toMonoidHom ψ) _
omit [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₃] in
instance isDiscreteRep_map_resFunctor_X₂ {K : Type u} [Group K] [TopologicalSpace K]
    (ψ : K →ₜ* G) :
    IsDiscreteRep (S.map (Rep.resFunctor ψ.toMonoidHom)).X₂ :=
  IsDiscreteRep.res (continuous_toMonoidHom ψ) _
omit [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] in
instance isDiscreteRep_map_resFunctor_X₃ {K : Type u} [Group K] [TopologicalSpace K]
    (ψ : K →ₜ* G) :
    IsDiscreteRep (S.map (Rep.resFunctor ψ.toMonoidHom)).X₃ :=
  IsDiscreteRep.res (continuous_toMonoidHom ψ) _
noncomputable def compactδRes (hS : S.ShortExact) (n : ℕ) :
    compactCohomologyRes φ S.X₃ n ⟶ compactCohomologyRes φ S.X₁ (n + 1) :=
  compactδ φ (Sᵥ := fun v => S.map (Rep.resFunctor (φ v).toMonoidHom)) (fun _ => 𝟙 _) hS
    (fun v => (Rep.shortExact_res (φ v).toMonoidHom).2 hS) n
variable (hS : S.ShortExact)
end Sequence
section Sign
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep D] {N : ℕ}
variable {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]
end Sign
section Embedding
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {n : ℕ}
end Embedding
section Core
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
structure CompactGroupDualityHypotheses (n : ℕ) [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep D] (t : compactCohomologyRes φ D 3 →+ ZMod n) (U₀ : OpenSubgroup G) : Prop where

  nonempty_addEquiv : Nonempty (D ≃+ ZMod n)

  subsingleton_four : ∀ (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M],
    (∀ m : M, n • m = 0) → Subsingleton (compactCohomologyRes φ M 4)

  bijective_coind : ∀ (U : OpenSubgroup G), U ≤ U₀ → ∀ {r s : ℕ} (h : r + s = 3),
    Function.Bijective (compactDualityMap φ D h t
      (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)))
namespace CompactGroupDualityHypotheses
variable {φ} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
  (H : CompactGroupDualityHypotheses φ n D t U₀)
end CompactGroupDualityHypotheses
end Core
section Steps
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
namespace CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
variable {r s : ℕ} (h₁ : r + 1 + s = 3) (h₀ : r + (s + 1) = 3)
end CompactGroupDualityHypotheses
end Steps
section Main
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
namespace CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
end CompactGroupDualityHypotheses
end Main
end GroundTheory.ProfCoh


