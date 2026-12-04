-- Prove2me | Definitions.hex_d7.hex_02.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
-- name    : GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:26:13.597784+00:00
-- url     : https://prove2.me/theorems/d702e8c8-43fa-54fd-a2a0-254e473cd542
-- title:
--   Devissage Natural
-- statement:
--   Definitions and structural lemmas for Devissage Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageNatural.lean

import Mathlib
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
section CupNatural
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  {A A' B B' C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] [IsDiscreteRep C]
noncomputable abbrev tateCompactCupResLeibniz (μ : A ⊗ B ⟶ C) :
    LeibnizPairing (tateCompactCochains φ ψ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _)
        (fun w => Rep.res (ψ w).toMonoidHom A) (fun _ => 𝟙 _)) (cochainsComplex B)
      (tateCompactCochains φ ψ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _)
        (fun w => Rep.res (ψ w).toMonoidHom C) (fun _ => 𝟙 _)) :=
  tateCompactCupLeibniz φ ψ μ (fun v => (Rep.resFunctor (φ v).toMonoidHom).map μ)
    (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map μ)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom μ)
    (fun w => resFunctor_map_comp_id (ψ w).toMonoidHom μ)
end CupNatural
section DualityNatural
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m)
  (t : tateCompactCohomologyRes φ ψ D m →+ ZMod n)
end DualityNatural
section Sign
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D] {N : ℕ}
  {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]
end Sign
end GroundTheory.ProfCoh


