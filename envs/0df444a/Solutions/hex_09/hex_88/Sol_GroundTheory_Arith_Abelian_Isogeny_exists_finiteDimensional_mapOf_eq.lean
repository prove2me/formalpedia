-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.exists_finiteDimensional_mapOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:42.23864+00:00
-- url     : https://prove2.me/submissions/fac85262-cc85-472b-bb2f-23d943acba24

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Theorems.hex_1e.hex_15.Thm_GroundTheory_Global_eq_of_add_mul_genY_eq
import Theorems.hex_c8.hex_18.Thm_GroundTheory_Global_ffCongr_aeval
import Theorems.hex_c4.hex_c3.Thm_GroundTheory_Arith_Abelian_Isogeny_congr_congr
import Theorems.hex_41.hex_ea.Thm_GroundTheory_Global_galFF_mem_adjoin_genX
import Theorems.hex_3a.hex_c5.Thm_GroundTheory_Global_map_toAlgHom_baseChange
import Theorems.hex_ab.hex_61.Thm_GroundTheory_Global_isAlgebraic_coeffs
import Theorems.hex_ae.hex_92.Thm_GroundTheory_Global_exists_map_eq_of_coeffs
import Theorems.hex_86.hex_8e.Thm_GroundTheory_Arith_Abelian_Isogeny_congr_alt
import Theorems.hex_29.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_congr_y
import Theorems.hex_3d.hex_69.Thm_GroundTheory_Arith_Abelian_Isogeny_conj_alt_bis
import Theorems.hex_43.hex_b7.Thm_GroundTheory_Arith_Abelian_Isogeny_conj_eq_self
import Theorems.hex_7c.hex_c9.Thm_GroundTheory_Arith_Abelian_Isogeny_conj_y
import Theorems.hex_02.hex_61.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_ratEmb_eq_x
import Theorems.hex_74.hex_f0.Thm_GroundTheory_Arith_Abelian_Isogeny_map_ofMap
import Theorems.hex_67.hex_3c.Thm_GroundTheory_Arith_Abelian_fieldRange_ratEmb
import Theorems.hex_82.hex_bc.Thm_GroundTheory_Arith_Abelian_galFF_genY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_1b.hex_e8.Thm_GroundTheory_Global_ffCongr_genY
import Theorems.hex_aa.hex_2c.Thm_GroundTheory_Global_ffMap_aeval
import Theorems.hex_9c.hex_36.Thm_GroundTheory_Global_ffMap_genX
import Theorems.hex_eb.hex_0c.Thm_GroundTheory_Global_ffMap_genY
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution
    (ψ : Isogeny (E.baseChange Ω) (E'.baseChange Ω)) :
    ∃ F₁ : IntermediateField F Ω, FiniteDimensional F F₁ ∧
      ∃ (φ : Isogeny (E.baseChange F₁) (E'.baseChange F₁))
        (h : (E.baseChange F₁).map (algebraMap F₁ Ω) = E.baseChange Ω)
        (h' : (E'.baseChange F₁).map (algebraMap F₁ Ω) = E'.baseChange Ω),
        φ.mapOf (algebraMap F₁ Ω) h h' = ψ := by
  classical
  have hfix : ∀ g : Ω ≃ₐ[algebraicClosure F Ω] Ω, ψ.conj (g.restrictScalars F) = ψ :=
    fun g => ψ.conj_eq_self _ (fun z hz => g.commutes ⟨z, mem_algebraicClosure_iff.mpr hz⟩)
  have hxfix : ∀ g : Ω ≃ₐ[algebraicClosure F Ω] Ω, galFF E (g.restrictScalars F) ψ.x = ψ.x :=
    fun g => by rw [← Isogeny.conj_alt_bis, hfix g]
  have hyfix : ∀ g : Ω ≃ₐ[algebraicClosure F Ω] Ω, galFF E (g.restrictScalars F) ψ.y = ψ.y :=
    fun g => by rw [← Isogeny.conj_y, hfix g]
  obtain ⟨r, hr⟩ := ψ.exists_ratEmb_eq_x
  obtain ⟨a, b, ha, hb, hab⟩ := exists_eq_add_mul_genY (E.baseChange Ω) ψ.y
  have ha' := ha
  have hb' := hb
  rw [← fieldRange_ratEmb] at ha' hb'
  obtain ⟨r₂, hr₂⟩ := ha'
  obtain ⟨r₃, hr₃⟩ := hb'
  change ratEmb (E.baseChange Ω) r₂ = a at hr₂
  change ratEmb (E.baseChange Ω) r₃ = b at hr₃
  have hab_fix : ∀ g : Ω ≃ₐ[algebraicClosure F Ω] Ω,
      galFF E (g.restrictScalars F) a = a ∧ galFF E (g.restrictScalars F) b = b := by
    intro g
    have e := hyfix g
    rw [hab, map_add, map_mul, galFF_genY] at e
    exact eq_of_add_mul_genY_eq (galFF_mem_adjoin_genX E _ ha) (galFF_mem_adjoin_genX E _ hb)
      ha hb e
  have h1 := isAlgebraic_coeffs (E := E) (r := r) (fun g => by rw [hr]; exact hxfix g)
  have h2 := isAlgebraic_coeffs (E := E) (r := r₂) (fun g => by rw [hr₂]; exact (hab_fix g).1)
  have h3 := isAlgebraic_coeffs (E := E) (r := r₃) (fun g => by rw [hr₃]; exact (hab_fix g).2)
  set S : Finset Ω := (r.num.coeffs ∪ r.denom.coeffs) ∪ (r₂.num.coeffs ∪ r₂.denom.coeffs) ∪
    (r₃.num.coeffs ∪ r₃.denom.coeffs) with hS
  have hSalg : ∀ c ∈ (S : Set Ω), _root_.IsIntegral F c := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rcases Finset.mem_union.mp hc with hc | hc
      · exact (h1 c hc).isIntegral
      · exact (h2 c hc).isIntegral
    · exact (h3 c hc).isIntegral
  set F₁ := IntermediateField.adjoin F (S : Set Ω)
  haveI : FiniteDimensional F F₁ := IntermediateField.finiteDimensional_adjoin hSalg
  obtain ⟨n₁, hn₁⟩ := exists_map_eq_of_coeffs (F := F) (S := S) (p := r.num)
    (fun c hc => by simp [hS, hc])
  obtain ⟨d₁, hd₁⟩ := exists_map_eq_of_coeffs (F := F) (S := S) (p := r.denom)
    (fun c hc => by simp [hS, hc])
  obtain ⟨n₂, hn₂⟩ := exists_map_eq_of_coeffs (F := F) (S := S) (p := r₂.num)
    (fun c hc => by simp [hS, hc])
  obtain ⟨d₂, hd₂⟩ := exists_map_eq_of_coeffs (F := F) (S := S) (p := r₂.denom)
    (fun c hc => by simp [hS, hc])
  obtain ⟨n₃, hn₃⟩ := exists_map_eq_of_coeffs (F := F) (S := S) (p := r₃.num)
    (fun c hc => by simp [hS, hc])
  obtain ⟨d₃, hd₃⟩ := exists_map_eq_of_coeffs (F := F) (S := S) (p := r₃.denom)
    (fun c hc => by simp [hS, hc])
  set σ₁ := algebraMap F₁ Ω
  set C₁ := E.baseChange F₁
  have h := map_toAlgHom_baseChange F₁ E
  have h' := map_toAlgHom_baseChange F₁ E'
  set ψ₁ := ψ.congr h.symm h'.symm
  set X₁ := genX C₁
  set x₁ : C₁.toAffine.FunctionField := aeval X₁ n₁ / aeval X₁ d₁
  set y₁ : C₁.toAffine.FunctionField :=
    aeval X₁ n₂ / aeval X₁ d₂ + aeval X₁ n₃ / aeval X₁ d₃ * genY C₁
  have hrat : ∀ (s : RatFunc Ω) (p q : Polynomial F₁), p.map σ₁ = s.num → q.map σ₁ = s.denom →
      ffMap σ₁ C₁ (aeval X₁ p / aeval X₁ q) = ffCongr h.symm (ratEmb (E.baseChange Ω) s) := by
    intro s p q hp hq
    conv_rhs => rw [← RatFunc.num_div_denom s]
    rw [ratEmb_div, map_div₀, map_div₀, ffCongr_aeval, ffCongr_aeval, ffMap_aeval, ffMap_aeval,
      ffMap_genX, hp, hq]
  have hx₁ : ffMap σ₁ C₁ x₁ = ψ₁.x := by
    rw [Isogeny.congr_alt, ← hr]
    exact hrat r n₁ d₁ hn₁ hd₁
  have hy₁ : ffMap σ₁ C₁ y₁ = ψ₁.y := by
    rw [Isogeny.congr_y, hab, map_add, map_mul, ← hr₂, ← hr₃, map_add, map_mul,
      hrat r₂ n₂ d₂ hn₂ hd₂, hrat r₃ n₃ d₃ hn₃ hd₃, ffMap_genY, ffCongr_genY]
  refine ⟨F₁, inferInstance, Isogeny.ofMap σ₁ ψ₁ x₁ y₁ hx₁ hy₁, h, h', ?_⟩
  rw [Isogeny.mapOf, Isogeny.map_ofMap]
  exact Isogeny.congr_congr h.symm h'.symm ψ
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
