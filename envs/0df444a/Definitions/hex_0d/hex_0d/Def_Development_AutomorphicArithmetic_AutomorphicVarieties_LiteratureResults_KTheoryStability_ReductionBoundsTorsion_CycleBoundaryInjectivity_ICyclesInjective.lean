-- Prove2me | Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:19.444686+00:00
-- url     : https://prove2.me/theorems/0d0d1817-0055-596d-a71d-1435cda0e09a
-- title:
--   ICycles Injective
-- statement:
--   Definitions and structural lemmas for ICycles Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ICyclesInjective.lean

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory groupHomology UpperTheory.V.KL Finsupp
namespace PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
def Dz (n : ℕ) : ((Fin (n + 1) → G) →₀ ℤ) →ₗ[ℤ] ((Fin n → G) →₀ ℤ) :=
  (inhomogeneousChains.d (Rep.trivial ℤ G ℤ) n).hom
theorem d_hom (n : ℕ) : ((inhomogeneousChains (Rep.trivial ℤ G ℤ)).d (n + 1) n).hom = Dz G n := by
  rw [inhomogeneousChains.d_def]; rfl
variable (k : ℕ)
theorem hnext : (ComplexShape.down ℕ).next (k + 1) = k := by simp
theorem hlift : (ModuleCat.ofHom (LinearMap.ker (Dz G k)).subtype :
      ModuleCat.of ℤ (LinearMap.ker (Dz G k)) ⟶ (inhomogeneousChains (Rep.trivial ℤ G ℤ)).X (k + 1)) ≫
      (inhomogeneousChains (Rep.trivial ℤ G ℤ)).d (k + 1) k = 0 := by
  rw [inhomogeneousChains.d_def]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact LinearMap.mem_ker.mp x.2
def cz : LinearMap.ker (Dz G k) →ₗ[ℤ] cycles (Rep.trivial ℤ G ℤ) (k + 1) :=
  ((inhomogeneousChains (Rep.trivial ℤ G ℤ)).liftCycles
    (ModuleCat.ofHom (LinearMap.ker (Dz G k)).subtype : ModuleCat.of ℤ (LinearMap.ker (Dz G k)) ⟶ _)
    k (hnext k) (hlift G k)).hom
def pz : LinearMap.ker (Dz G k) →ₗ[ℤ] grpH G (k + 1) :=
  (π (Rep.trivial ℤ G ℤ) (k + 1)).hom ∘ₗ cz G k
variable {G} {H : Type} [Group H] (f : G →* H)
theorem chainsMap_hom (n : ℕ) :
    ((chainsMap f (trivHom f)).f n).hom = Finsupp.lmapDomain ℤ ℤ (fun (g : Fin n → G) i => f (g i)) := by
  rw [chainsMap_f_hom]
  apply Finsupp.lhom_ext
  intro g a
  simp [trivHom]
  rfl
theorem map_mem_ker (x : (Fin (k + 1) → G) →₀ ℤ) (hx : x ∈ LinearMap.ker (Dz G k)) :
    Finsupp.lmapDomain ℤ ℤ (fun (g : Fin (k + 1) → G) i => f (g i)) x ∈ LinearMap.ker (Dz H k) := by
  rw [LinearMap.mem_ker] at hx ⊢
  have := congrArg (fun φ => φ.hom x) ((chainsMap f (trivHom f)).comm (k + 1) k)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  rw [d_hom, d_hom, chainsMap_hom, chainsMap_hom] at this
  rw [this, hx, map_zero]
end PositivityTheory.KB.NaturalTheta


