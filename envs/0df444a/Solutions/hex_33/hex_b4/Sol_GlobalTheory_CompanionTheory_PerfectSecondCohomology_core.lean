-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:27.284136+00:00
-- url     : https://prove2.me/submissions/6ba747ab-b585-49f2-9a15-dedcfe225587

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_eq_ker_and_split
import Theorems.hex_e4.hex_36.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_ker_retract
import Theorems.hex_26.hex_0b.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_finite_projective_of_split
import Theorems.hex_dc.hex_e1.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_qIso_unit
import Theorems.hex_d5.hex_ae.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_second_cohomology_comparison_surjective
import Theorems.hex_c4.hex_ef.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_fibre1
import Theorems.hex_e7.hex_8c.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_fibre2
import Theorems.hex_27.hex_6e.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_second_cohomology_comparison_injective
import Theorems.hex_01.hex_bc.Thm_GlobalTheory_CatCoh_H1_mk_eq_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_CatCoh_H2_mk_eq_mk
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_CatCoh_commAlgFunctorCocyclesOne_eq_ker
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_CechDR_Hyp1_mk_eq_mk
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_03.hex_88.Thm_GlobalTheory_CechDR_Hyp2_mk_eq_mk
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] [Finite C] [∀ T T' : C, Finite (T ⟶ T')]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution (F : C ⥤ CommAlgCat.{0} R) (g : ℕ) (hP : Perf F) (hV : VB R (H1 F) g) (hBC : H1CommutesBaseChange F)
    (hW : ∀ (k : Type) [Field k] [Algebra R k], ∃ (F' : C ⥤ CommAlgCat.{0} k) (_ : BC F F'), Wedge F') :
    VB R (H2 F) (g.choose 2) ∧ Submodule.span R (Set.range fun x : H1 F × H1 F ↦ cup F x.1 x.2) = ⊤ := by
  obtain ⟨P₀, P₁, P₂, P₃, a₀, a₁, a₂, ψ₀, ψ₁, ψ₂, ⟨f0, p0⟩, ⟨f1, p1⟩, ⟨f2, p2⟩, ⟨f3, p3⟩, h10, h21, hc1, hc2,
    ⟨ψ₃, hc3⟩, hQ⟩ := hP
  have hq1 : ∀ (k : Type) [CommRing k] [Algebra R k] (x : k ⊗[R] P₁), a₁.lTensor k x = 0 →
      (∃ y, (d0 F).lTensor k y = ψ₁.lTensor k x) → ∃ y, a₀.lTensor k y = x :=
    fun k _ _ ↦ (hQ (ModuleCat.of R k)).2.1.1
  have hq2 : ∀ (k : Type) [CommRing k] [Algebra R k] (x : k ⊗[R] P₂), a₂.lTensor k x = 0 →
      (∃ y, (d1 F).lTensor k y = ψ₂.lTensor k x) → ∃ y, a₁.lTensor k y = x :=
    fun k _ _ ↦ (hQ (ModuleCat.of R k)).2.2.1
  have hR1 : QIsoAt a₀ a₁ (d0 F) (d1 F) ψ₁ := qIso_unit _ _ _ _ _ (hQ (ModuleCat.of R R)).2.1
  have hR2 : QIsoAt a₁ a₂ (d1 F) (d2 F) ψ₂ := qIso_unit _ _ _ _ _ (hQ (ModuleCat.of R R)).2.2
  have hθ₁ : Function.Surjective (H1.mk F ∘ₗ q1 a₁ ψ₁ ψ₂ hc2) := fun c ↦ by
    obtain ⟨z, rfl⟩ := H1.mk_surjective F c
    have hz : z.1 ∈ LinearMap.ker (d1 F) := (commAlgFunctorCocyclesOne_eq_ker F).le z.2
    obtain ⟨x, y, hx, h⟩ := hR1.2 z.1 hz
    exact ⟨⟨x, hx⟩, H1.mk_eq_mk.2 ⟨y, h.symm⟩⟩
  have hθ₂ : Function.Surjective (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3) := fun c ↦ by
    obtain ⟨z, rfl⟩ := H2.mk_surjective F c
    obtain ⟨x, y, hx, h⟩ := hR2.2 z.1 ((mem_Z2_iff F z.1).1 z.2)
    exact ⟨⟨x, hx⟩, H2.mk_eq_mk.2 ⟨y, h.symm⟩⟩
  set S' : Submodule R (H2 F) := Submodule.span R (Set.range fun x : H1 F × H1 F ↦ cup F x.1 x.2) with hS'
  set W : Submodule R P₂ := (S'.comap (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3)).map (LinearMap.ker a₂).subtype with hWdef
  have hWle : W ≤ LinearMap.ker a₂ := Submodule.map_subtype_le _ _
  have haW : LinearMap.range a₁ ≤ W := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨a₁ x, LinearMap.congr_fun h21 x⟩, ?_, rfl⟩
    have : (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3) ⟨a₁ x, LinearMap.congr_fun h21 x⟩ = 0 :=
      H2.mk_eq_zero.2 ⟨ψ₁ x, (LinearMap.congr_fun hc2 x).symm⟩
    exact Submodule.mem_comap.2 (this ▸ S'.zero_mem)
  have hcup : ∀ a b, ∃ x : W, H2.mk F (q2 a₂ ψ₂ ψ₃ hc3 (Submodule.inclusion hWle x)) = cup F a b := fun a b ↦ by
    obtain ⟨y, hy⟩ := hθ₂ (cup F a b)
    refine ⟨⟨y.1, y, ?_, rfl⟩, hy⟩
    exact (Submodule.mem_comap.2 (hy ▸ Submodule.subset_span ⟨(a, b), rfl⟩))
  have hk1 : ∀ (m : Ideal R) [m.IsMaximal] (x : m.ResidueField ⊗[R] P₁), a₁.lTensor m.ResidueField x = 0 →
      x ∈ LinearMap.range ((LinearMap.ker a₁).subtype.lTensor m.ResidueField) := fun m _ x hx ↦ by
    obtain ⟨F', bc, -⟩ := hW m.ResidueField
    obtain ⟨e, he⟩ := hBC m.ResidueField F' bc
    exact fibre1 a₀ a₁ ψ₁ ψ₂ bc h10 hc2 e he hθ₁ (hq1 _) x hx
  have hk2 : ∀ (m : Ideal R) [m.IsMaximal] (x : m.ResidueField ⊗[R] P₂), a₂.lTensor m.ResidueField x = 0 →
      x ∈ LinearMap.range (W.subtype.lTensor m.ResidueField) := fun m _ x hx ↦ by
    obtain ⟨F', bc, hw⟩ := hW m.ResidueField
    obtain ⟨e, he⟩ := hBC m.ResidueField F' bc
    exact fibre2 a₁ a₂ ψ₁ ψ₂ ψ₃ bc hc2 hc3 e he hw W haW hWle hcup (hq2 _) x hx
  obtain ⟨-, r₁, hr₁⟩ := eq_ker_and_split a₁ (LinearMap.ker a₁) le_rfl hk1
  obtain ⟨hWeq, -⟩ := eq_ker_and_split a₂ W hWle hk2
  have hk2' : ∀ (m : Ideal R) [m.IsMaximal] (x : m.ResidueField ⊗[R] P₂), a₂.lTensor m.ResidueField x = 0 →
      x ∈ LinearMap.range ((LinearMap.ker a₂).subtype.lTensor m.ResidueField) := by
    rw [← hWeq]; exact hk2
  obtain ⟨-, r₂, hr₂⟩ := eq_ker_and_split a₂ (LinearMap.ker a₂) le_rfl hk2'
  obtain ⟨ρ, hρ⟩ := ker_retract a₂ le_rfl r₂ hr₂
  have hYp : Module.Projective R (LinearMap.ker a₂) :=
    Module.Projective.of_split (LinearMap.ker a₂).subtype ρ hρ
  have hYf : Module.Finite R (LinearMap.ker a₂) :=
    Module.Finite.of_surjective ρ fun y ↦ ⟨y.1, LinearMap.congr_fun hρ y⟩

  let l₁ : P₁ ⧸ LinearMap.ker a₁ →ₗ[R] P₂ := (LinearMap.ker a₁).liftQ a₁ le_rfl
  let π : P₂ →ₗ[R] P₂ := l₁ ∘ₗ r₁
  have hπ1 : ∀ x, π (a₁ x) = a₁ x := fun x ↦ by
    have := LinearMap.congr_fun hr₁ (Submodule.Quotient.mk x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply] at this
    simp only [π, LinearMap.comp_apply, this]
    rfl
  have hπ2 : ∀ y, ∃ x, π y = a₁ x := fun y ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (r₁ y)
    exact ⟨x, by simp only [π, LinearMap.comp_apply, ← hx]; rfl⟩
  have hτ : ∀ y : LinearMap.ker a₂, ((LinearMap.id - π) ∘ₗ (LinearMap.ker a₂).subtype) y ∈ LinearMap.ker a₂ := fun y ↦ by
    obtain ⟨x, hx⟩ := hπ2 y.1
    have h1 : a₂ y.1 = 0 := y.2
    have h2 : a₂ (a₁ x) = 0 := LinearMap.congr_fun h21 x
    simp [hx, h1, h2]
  have hb0 : ∀ (x : P₁) (hx : a₁ x ∈ LinearMap.ker a₂), (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3) ⟨a₁ x, hx⟩ = 0 := fun x _ ↦
    H2.mk_eq_zero.2 ⟨ψ₁ x, (LinearMap.congr_fun hc2 x).symm⟩
  have hFP : Module.Finite R (H2 F) ∧ Module.Projective R (H2 F) := by
    refine finite_projective_of_split (H2.mk F ∘ₗ q2 a₂ ψ₂ ψ₃ hc3) hθ₂
      (LinearMap.codRestrict _ _ hτ) (fun y hy ↦ ?_) (fun y ↦ ?_)
    · obtain ⟨f, hf⟩ := H2.mk_eq_zero.1 hy
      obtain ⟨u, hu⟩ := hR2.1 y.1 y.2 ⟨f, hf⟩
      refine Subtype.ext ?_
      show y.1 - π y.1 = 0
      rw [← hu, hπ1, sub_self]
    · obtain ⟨x, hx⟩ := hπ2 y.1
      have hm : a₁ x ∈ LinearMap.ker a₂ := LinearMap.congr_fun h21 x
      have h1 : LinearMap.codRestrict _ _ hτ y = y - ⟨a₁ x, hm⟩ := Subtype.ext (by
        show y.1 - π y.1 = y.1 - a₁ x
        rw [hx])
      rw [h1, map_sub, hb0, sub_zero]
  obtain ⟨hfin, hproj⟩ := hFP
  refine ⟨⟨hfin, hproj, fun p ↦ ?_⟩, ?_⟩
  · obtain ⟨hf1, hp1, hr⟩ := hV
    obtain ⟨F', bc, hw⟩ := hW p.asIdeal.ResidueField
    obtain ⟨e, he⟩ := hBC _ F' bc
    have hinj : Function.Injective ((LinearMap.ker a₂).subtype.lTensor p.asIdeal.ResidueField) :=
      Function.LeftInverse.injective (g := ρ.lTensor _) fun x ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hρ, LinearMap.lTensor_id]; rfl
    have hΦi := second_cohomology_comparison_injective a₁ a₂ ψ₁ ψ₂ ψ₃ bc hc2 hc3 h21 hθ₂ (hq2 _) hinj
    have hΦs : Function.Surjective (Phi2 bc) := fun c ↦ by
      obtain ⟨s, hs⟩ := second_cohomology_comparison_surjective bc (q2 a₂ ψ₂ ψ₃ hc3) (fun a b ↦ hθ₂ (cup F a b)) e he hw c
      exact ⟨_, hs⟩
    let E := LinearEquiv.ofBijective (Phi2 bc) ⟨hΦi, hΦs⟩
    obtain ⟨E2, -⟩ := hw
    have h1 : Module.finrank p.asIdeal.ResidueField (H1 F') = g := by
      rw [← e.finrank_eq]
      have := Module.rankAtStalk_eq (M := H1 F) p
      rw [hr p] at this
      exact this.symm
    have hfin' : Module.Finite p.asIdeal.ResidueField (H1 F') := Module.Finite.equiv e
    rw [Module.rankAtStalk_eq p]
    show Module.finrank _ (p.asIdeal.ResidueField ⊗[R] H2 F) = _
    rw [E.finrank_eq, ← E2.finrank_eq, exteriorPower.finrank_eq, h1]
  · rw [eq_top_iff]
    intro c _
    obtain ⟨y, rfl⟩ := hθ₂ c
    have hy : y.1 ∈ W := hWeq.symm ▸ y.2
    obtain ⟨y', hy', he⟩ := hy
    have : y' = y := Subtype.ext he
    subst this
    exact hy'
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
