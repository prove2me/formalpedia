-- Prove2me | Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:05:38.567859+00:00
-- url     : https://prove2.me/theorems/b2d00e52-e31d-4f7a-868a-d33fe2f99d7b
-- title:
--   Is VBOne Of Chart Generators
-- statement:
--   Definitions and structural lemmas for Is VBOne Of Chart Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsVBOneOfChartGenerators.lean

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E : Type} [AddCommGroup E] [Module Ω E]
section Units
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : Cpt ξ}
end Units
namespace Lat
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
theorem mem_dual {L : Lat ξ E} {p : Cpt ξ} {w : Module.Dual Ω E} :
    w ∈ L.dual p ↔ ∀ e ∈ L p, w e ∈ regAt ξ p := Iff.rfl
theorem IsFrameAt.dual {L : Lat ξ E} {r : ℕ} (b : Module.Basis (Fin r) Ω E) {p : Cpt ξ}
    (h : L.IsFrameAt b p) : L.dual.IsFrameAt b.dualBasis p := by
  refine ⟨b.dualBasis.linearIndependent, le_antisymm ?_ ?_⟩
  · intro w hw
    have hb : ∀ i, w (b i) ∈ regAt ξ p := fun i =>
      mem_dual.1 hw (b i) (by rw [h.2]; exact Submodule.subset_span ⟨i, rfl⟩)
    have hsum : w = ∑ i, w (b i) • b.dualBasis i := by
      simpa [Module.Basis.coe_dualBasis] using (b.sum_dual_apply_smul_coord w).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (⟨w (b i), hb i⟩ : regAt ξ p)
      (Submodule.subset_span ⟨i, rfl⟩ : b.dualBasis i ∈ Submodule.span (regAt ξ p) (Set.range b.dualBasis))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine mem_dual.2 fun e he => ?_
    rw [h.2] at he
    induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [Module.Basis.dualBasis_apply_self]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | zero => simpa using zero_mem _
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul a x _ hx =>
      have : (b.dualBasis i) (a • x) = (a : Ω) * (b.dualBasis i) x := by
        rw [show a • x = (a : Ω) • x from rfl, map_smul, smul_eq_mul]
      rw [this]
      exact mul_mem a.2 hx
end Lat
section Pull
variable {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
theorem Dominates.map_genPt (h : Dominates ξ' ξ f i) : f (genPt ξ') = genPt ξ := by
  let pt' : Spec (CommRingCat.of Ω') := IsLocalRing.closedPoint Ω'
  let pt : Spec (CommRingCat.of Ω) := IsLocalRing.closedPoint Ω
  have h1 : (ξ' ≫ f) pt' = (Spec.map (CommRingCat.ofHom i) ≫ ξ) pt' :=
    congrArg (fun g : Spec (CommRingCat.of Ω') ⟶ X => g pt') h
  have h2 : (Spec.map (CommRingCat.ofHom i)) pt' = pt :=
    (inferInstance : Subsingleton (PrimeSpectrum Ω)).elim _ _
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h2] at h1
  exact h1
theorem Dominates.specializes (h : Dominates ξ' ξ f i) (p' : Cpt ξ') : genPt ξ ⤳ f p'.1 := by
  rw [← h.map_genPt]
  exact p'.2.map f.continuous
end Pull
namespace Lat
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
section Multi
variable {K : Type} [Fintype K] {ι : K → Type} {y : (Σ k, ι k) → Ω}
end Multi
section Single
variable {κ : Type} {x : κ → Ω}
end Single
end Lat
end GlobalTheory.CompanionTheory.Ar


