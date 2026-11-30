-- Prove2me | Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:19.039576+00:00
-- url     : https://prove2.me/theorems/dce07698-fa47-5e0f-bc9d-9c81378dd8f5
-- title:
--   Projective Of Is Locally Constant Finrank Fiber
-- statement:
--   Definitions and structural lemmas for Projective Of Is Locally Constant Finrank Fiber, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Theorems.hex_bc.hex_31.Thm_GlobalTheory_Avoid_exists_basis_map_one_tmul_of_surjective
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_baseChange_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
namespace GlobalTheory
namespace Semicont
section Fibre
variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
theorem baseChange_surjective_iff (S : Type*) [CommRing S] [Algebra R S] (φ : M →ₗ[R] N) :
    Surjective (φ.baseChange S) ↔ Subsingleton (S ⊗[R] (N ⧸ LinearMap.range φ)) := by
  rw [(baseChangeQuotEquiv S (LinearMap.range φ)).toEquiv.subsingleton_congr, baseChange_range,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
theorem isOpen_setOf_baseChange_surjective [Module.Finite R N] (φ : M →ₗ[R] N) :
    IsOpen {p : PrimeSpectrum R | Surjective (φ.baseChange p.asIdeal.ResidueField)} := by
  have h := (Module.isClosed_support (R := R) (M := N ⧸ LinearMap.range φ)).isOpen_compl
  convert h using 1
  ext p
  rw [Set.mem_setOf_eq, baseChange_surjective_iff, Set.mem_compl_iff,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
theorem exists_baseChange_surjective [Module.Finite R M] (k : Type*) [Field k] [Algebra R k] :
    ∃ φ : (Fin (finrank k (k ⊗[R] M)) → R) →ₗ[R] M, Surjective (φ.baseChange k) := by
  obtain ⟨σ, b, -, hb⟩ := Avoid.exists_basis_map_one_tmul_of_surjective (K := R) (L := k) (V := M)
    rfl LinearMap.id surjective_id id (by simp)
  refine ⟨Fintype.linearCombination R σ, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨1 ⊗ₜ Pi.single j 1, by simp [hb]⟩
theorem finrank_baseChange_fin (k : Type*) [Field k] [Algebra R k] (n : ℕ) :
    finrank k (k ⊗[R] (Fin n → R)) = n := by
  rw [(TensorProduct.piScalarRight R k k (Fin n)).finrank_eq]
  simp
theorem eventually_finrank_fiber_le [Module.Finite R M] (p : PrimeSpectrum R) :
    ∀ᶠ q : PrimeSpectrum R in 𝓝 p,
      finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[R] M) ≤
        finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) := by
  obtain ⟨φ, hφ⟩ := exists_baseChange_surjective (R := R) (M := M) p.asIdeal.ResidueField
  filter_upwards [(isOpen_setOf_baseChange_surjective φ).mem_nhds hφ] with q hq
  exact (LinearMap.finrank_le_finrank_of_surjective hq).trans_eq (finrank_baseChange_fin _ _)
variable (M) in

theorem isLocallyConstant_finrank_fiber [Module.Finite R M] [Module.Projective R M] :
    IsLocallyConstant fun p : PrimeSpectrum R =>
      finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) := by
  have := Module.finitePresentation_of_projective R M
  convert Module.isLocallyConstant_rankAtStalk (R := R) (M := M) using 2 with p
  exact (Module.rankAtStalk_eq p).symm
end Fibre
section Regular
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
end Regular
section Field
variable {k : Type*} [Field k] {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module k V₀]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
theorem finrank_homology_add_finrank_range [Module.Finite k V₁]
    (f : V₀ →ₗ[k] V₁) (g : V₁ →ₗ[k] V₂) (hfg : g ∘ₗ f = 0) :
    finrank k (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) +
      finrank k (LinearMap.range f) + finrank k (LinearMap.range g) = finrank k V₁ := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).submoduleOf (LinearMap.ker g))
  rw [(Submodule.submoduleOfEquivOfLe (LinearMap.range_le_ker_iff.2 hfg)).finrank_eq] at h1
  have h2 := g.finrank_range_add_finrank_ker
  omega
theorem finrank_homology_add_finrank [Module.Finite k V₁] [Module.Finite k V₂]
    (f : V₀ →ₗ[k] V₁) (g : V₁ →ₗ[k] V₂) (hfg : g ∘ₗ f = 0) :
    finrank k (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) +
      finrank k V₂ = finrank k (V₁ ⧸ LinearMap.range f) + finrank k (V₂ ⧸ LinearMap.range g) := by
  have h1 := finrank_homology_add_finrank_range f g hfg
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range g)
  omega
end Field
section ThreeTerm
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
theorem finrank_baseChange_homology_add (k : Type*) [Field k] [Algebra R k]
    [Module.Finite R M₁] [Module.Finite R M₂]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (hfg : g ∘ₗ f = 0) :
    finrank k (LinearMap.ker (g.baseChange k) ⧸
        (LinearMap.range (f.baseChange k)).submoduleOf (LinearMap.ker (g.baseChange k))) +
      finrank k (k ⊗[R] M₂) =
      finrank k (k ⊗[R] (M₁ ⧸ LinearMap.range f)) + finrank k (k ⊗[R] (M₂ ⧸ LinearMap.range g)) := by
  rw [(baseChangeQuotEquiv k _).finrank_eq, (baseChangeQuotEquiv k _).finrank_eq,
    baseChange_range, baseChange_range]
  exact finrank_homology_add_finrank _ _
    (by rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_zero])
theorem upperSemicontinuous_finrank_linearMap_homology
    [Module.Finite R M₁] [Module.Finite R M₂] [Module.Projective R M₂]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (hfg : g ∘ₗ f = 0) :
    UpperSemicontinuous fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      (LinearMap.ker (g.baseChange p.asIdeal.ResidueField) ⧸
        (LinearMap.range (f.baseChange p.asIdeal.ResidueField)).submoduleOf
          (LinearMap.ker (g.baseChange p.asIdeal.ResidueField))) := by
  intro p n hn
  filter_upwards [eventually_finrank_fiber_le (M := M₁ ⧸ LinearMap.range f) p,
    eventually_finrank_fiber_le (M := M₂ ⧸ LinearMap.range g) p,
    (isLocallyConstant_finrank_fiber M₂).eventually_eq p] with q h1 h2 h3
  have h4 := finrank_baseChange_homology_add p.asIdeal.ResidueField f g hfg
  have h5 := finrank_baseChange_homology_add q.asIdeal.ResidueField f g hfg
  beta_reduce at hn ⊢
  omega
end ThreeTerm
section Valuation
variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {M₀ M₁ : Type*}
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
end Valuation
section Additive
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
end Additive
section Complex
open CategoryTheory Limits
universe v u₁ u₂
end Complex
end Semicont
section Main
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
theorem map_iCycles_d {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) (i j : ι) :
    F.map (K.iCycles i) ≫ ((F.mapHomologicalComplex c).obj K).d i j = 0 :=
  (F.map_comp _ _).symm.trans ((congrArg F.map (K.iCycles_d i j)).trans (F.map_zero _ _))
example : UpperSemicontinuous fun p : PrimeSpectrum ℤ => finrank p.asIdeal.ResidueField
    (LinearMap.ker ((0 : ℤ →ₗ[ℤ] ℤ).baseChange p.asIdeal.ResidueField) ⧸
      (LinearMap.range ((LinearMap.lsmul ℤ ℤ 2).baseChange p.asIdeal.ResidueField)).submoduleOf
        (LinearMap.ker ((0 : ℤ →ₗ[ℤ] ℤ).baseChange p.asIdeal.ResidueField))) :=
  upperSemicontinuous_finrank_linearMap_homology _ _ (LinearMap.zero_comp _)
end Main
end GlobalTheory


