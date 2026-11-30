-- Prove2me | solution 1 for GlobalTheory.FamRigid.ex_eq_of_level_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:34.480559+00:00
-- url     : https://prove2.me/submissions/57b7fc3d-8493-498c-85a5-f7e71821b6f0

import Mathlib
import Definitions.hex_7d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUniqueStatement
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEqNsmulOfDvdPairing
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_40.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_InversionStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_99.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniformizationPeriodLatticeChange
import Theorems.hex_3e.hex_e2.Thm_GlobalTheory_FamRigid_finite_order
import Theorems.hex_fa.hex_c5.Thm_GlobalTheory_LevelHalf_trivial_mod_of_trivial_on_half
import Theorems.hex_e8.hex_50.Thm_GlobalTheory_T_familyUnif_exp_unique_alt
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix nonZeroDivisors
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
open GlobalTheory GlobalTheory.FamRigid
namespace GlobalTheory.FamRigid
theorem _root_.solution : (∀ (Y : Type) [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] (σ : Y ≃ₗ[ℤ] Y) (n M : ℕ), 0 < n → σ ^ n = 1 → 3 ≤ M → (∀ y, ∃ z, σ y = y + M • z) → σ = 1) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (U : FamilyUnif Xo σ ty) (i : Fin U.n) (P P' : (U.Di i).La →+ (Fin g → ℂ)) (gam : (U.Di i).La ≃ₗ[𝓞 E] (U.Di i).La) (h₀ : Matrix (Fin g) (Fin g) ℂ), IsPeriod (U.Di i) ty P → IsPeriod (U.Di i) ty P' → (∀ a b, (U.Di i).EF (gam a) (gam b) = (U.Di i).EF a b) → (∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) (U.Di i).La), ∃ e, gam a = a + l.M • e) → (∀ a, ∃ e, gam a = a + l.A • e) → (∀ a, P' (gam a) = h₀ *ᵥ P a) → IsUnit h₀.det ∧ U.u i P = U.u i P' ∧ ∀ z, (U.ex i P' (h₀ *ᵥ z)).left = (U.ex i P z).left := by
  intro hMink E _ _ _ H D l Xo σ g ty U i P P' gam h₀ hP hP' hiso hM hA hh
  have hsurj : Function.Surjective h₀.mulVec := by
    have : LinearMap.range (h₀.mulVecLin.restrictScalars ℝ) = ⊤ := by
      rw [eq_top_iff, ← hP'.2.2.2.1, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨P (gam.symm a), by simp [← hh]⟩
    exact LinearMap.range_eq_top.1 this
  have hu : IsUnit h₀ := Matrix.mulVec_surjective_iff_isUnit.1 hsurj
  have hpt : U.u i P = U.u i P' := (U.fibre i P P' hP hP').2
    ⟨gam, LinearEquiv.ofBijective h₀.mulVecLin ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, hsurj⟩,
      hiso, hM, hA, hh⟩
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1 hu, hpt, ?_⟩
  obtain ⟨h₁, gam₁, hex, hh₁, hiso₁, hM₁, -⟩ :=
    GlobalTheory.T.familyUnif_exp_unique_alt E H D l Xo σ g ty U i i P P' hP hP' hpt
  have hM₁' : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) (U.Di i).La),
      ∃ e, gam₁ a = a + l.M • e := by
    intro a ha
    refine Submodule.smul_induction_on ha ?_ ?_
    · intro v hv b _
      obtain ⟨c, e, rfl⟩ := U.t_surj i b
      obtain ⟨e₁, he₁⟩ := hM₁ (v • c) (Submodule.smul_mem_smul hv Submodule.mem_top)
      obtain ⟨r, hr⟩ : l.M ∣ l.M' := Nat.dvd_lcm_left _ _
      refine ⟨e₁ + r • (gam₁ (v • e) - v • e), ?_⟩
      rw [smul_add, ← map_smul, smul_comm v, map_add, he₁, map_nsmul, hr, smul_add, smul_smul,
        smul_sub]
      abel
    · rintro x y ⟨e, he⟩ ⟨e', he'⟩
      exact ⟨e + e', by rw [map_add, he, he', smul_add]; abel⟩
  have f₀ := GlobalTheory.LevelHalf.trivial_mod_of_trivial_on_half E H (U.Di i) l gam hiso hM
  have f₁ := GlobalTheory.LevelHalf.trivial_mod_of_trivial_on_half E H (U.Di i) l gam₁ hiso₁ hM₁'
  haveI := (U.Di i).fin
  haveI : Module.Finite ℤ (U.Di i).La := Module.Finite.trans (𝓞 E) _
  obtain ⟨-, hinj, hd, hsp, Hm, -, hp, hE⟩ := hP'
  haveI : Module.IsTorsionFree ℤ (U.Di i).La :=
    Function.Injective.moduleIsTorsionFree P' hinj (fun r x => map_zsmul P' r x)
  haveI : Module.Free ℤ (U.Di i).La := Module.free_of_finite_type_torsion_free'
  let δ : (U.Di i).La ≃ₗ[ℤ] (U.Di i).La := (gam₁.symm.trans gam).toAddEquiv.toIntLinearEquiv
  have hδ : ∀ a, δ a = gam (gam₁.symm a) := fun a => rfl
  obtain ⟨n, hn, hδn⟩ := finite_order P' hinj hd hsp Hm hp δ
    (h₀.mulVecLin ∘ₗ h₁.symm.toLinearMap)
    (fun a => by
      have := hh₁ (gam₁.symm a)
      rw [gam₁.apply_symm_apply] at this
      rw [hδ, hh, this]
      simp)
    (fun a b => by
      rw [hE, hE, hδ, hδ, hiso, ← hiso₁, gam₁.apply_symm_apply, gam₁.apply_symm_apply])
  have hδ1 := hMink _ δ n l.M hn hδn l.three_le (fun y => by
    obtain ⟨e, he⟩ := f₀ (gam₁.symm y)
    obtain ⟨e', he'⟩ := f₁ (gam₁.symm y)
    rw [gam₁.apply_symm_apply] at he'
    refine ⟨e - e', ?_⟩
    rw [hδ, he, smul_sub]
    conv_rhs => rw [he']
    abel)
  have hg : ∀ a, gam a = gam₁ a := fun a => by
    have := hδ (gam₁ a)
    rw [hδ1, gam₁.symm_apply_apply] at this
    exact this.symm
  have hlin : h₀.mulVecLin.restrictScalars ℝ = h₁.toLinearMap.restrictScalars ℝ := by
    refine LinearMap.ext_on hP.2.2.2.1 ?_
    rintro _ ⟨a, rfl⟩
    change h₀ *ᵥ P a = h₁ (P a)
    rw [← hh, ← hh₁, hg]
  intro z
  have : h₀ *ᵥ z = h₁ z := LinearMap.congr_fun hlin z
  rw [this, hex]
end GlobalTheory.FamRigid
