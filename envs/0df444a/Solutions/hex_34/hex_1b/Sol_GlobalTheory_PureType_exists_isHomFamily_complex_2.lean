-- Prove2me | solution 2 for GlobalTheory.PureType.exists_isHomFamily_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:58:07.080119+00:00
-- url     : https://prove2.me/submissions/7441c228-2b7c-4ed7-9197-49a646b20727

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_5a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomOfLinearScalingHermForm
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Definitions.hex_55.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreThetaStatement
import Definitions.hex_de.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PureTypeVectorSpansQuadraticLattice
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_PureType_eq_const
import Theorems.hex_1f.hex_63.Thm_GlobalTheory_PureType_hermForm_of_isQuadLattice
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_PureType_hermForm_line
import Theorems.hex_ef.hex_9c.Thm_GlobalTheory_PureType_polarised_of_sabMap
import Theorems.hex_21.hex_39.Thm_GlobalTheory_PureType_isTangent_scaleVec
import Theorems.hex_8b.hex_84.Thm_GlobalTheory_CMCurveTest_isDiff_scaleVec
import Theorems.hex_da.hex_3b.Thm_GlobalTheory_ComplexPoints_over_hom_ext_of_complexPoints
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_08.hex_8b.Thm_GlobalTheory_PureType_period_rt_smul
import Theorems.hex_4e.hex_79.Thm_GlobalTheory_T_familyUniformisation_fibre_theta
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_exists_hom_of_linear_scaling_hermForm
import Theorems.hex_9e.hex_b1.Thm_GlobalTheory_isReduced_of_smooth_complex
import Theorems.hex_57.hex_c4.Thm_GlobalTheory_lbIso_pow_of_hermForm_pull_eq
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureType
theorem _root_.solution (hT : ThetaUnifAV) (hW : Out.WeilSt) {D : Datum H} {l : Level H} {Xo : Moduli D l}
    {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n)
    {Pe : (FU.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (FU.Di i) ty Pe) {t : SAB H (Sp ℂ)}
    (m : SABMap t Xo.univ.t (FU.u i Pe)) {PC : Out.PolAV (Sp ℂ)} (u₀ : HolUnif PC.A PC.L PC.g) {c : ℂ}
    (hg : PC.g = 1) (hu : IsThetaUnif u₀) (hc : c ≠ 0) (hΛ : IsQuadLattice u₀.Λ H.d c) {ρ : ℂ}
    (hρ : ρ ^ 2 = -(H.d : ℂ)) :
    ∃ φ : lat hP ρ → (PC.A ⟶ t.G),
      (∀ v, IsTangent v → IsHomFamily t PC.A PC.L v (lat hP ρ) ρ Set.univ φ) ∧
      ∀ a z, (u₀.ex fun _ => c * z).left ≫ (φ a).left ≫ m.φ = (FU.ex i Pe (z • Pe a)).left := by
  obtain ⟨hab, ⟨d, hd⟩, hs, ham, hk, hL⟩ := polarised_of_sabMap Xo.univ.proper Xo.univ.ample Xo.univ.ktriv m
  let P : Out.PolAV (Sp ℂ) :=
    { A := t.G, g := d, smoothDim := hd, L := t.PP.L, isLB := t.PP.isLB, ample := ham, ktriv := hk, isAb := hab
      rigid := ⟨t.PP.rig, t.PP.rigGen⟩, sym := hs }
  obtain ⟨u, Hm, χ, F, hAH, -, hD, hθ, hex, hF, hE⟩ :=
    T.familyUniformisation_fibre_theta hT hW E H D l Xo σ g ty FU i Pe hP P m.φ m.cart hL
  obtain ⟨Hm₀, χ₀, Ef, hAH₀, hD₀, -, hθ₀, hE₀, hb⟩ := hu
  let i₀ : Fin PC.g := ⟨0, by omega⟩
  let G : lat hP ρ → (Fin PC.g → ℂ) →ₗ[ℂ] (Fin P.g → ℂ) := fun a =>
    F.toLinearMap ∘ₗ LinearMap.toSpanSingleton ℂ _ (Pe a) ∘ₗ (c⁻¹ • LinearMap.proj i₀)
  have hG : ∀ a z, G a (fun _ => c * z) = F (z • Pe a) := fun a z => by
    simp [G, inv_mul_cancel_left₀ hc]
  have hall : ∀ x : Fin PC.g → ℂ, ∃ z, x = fun _ => c * z := fun x =>
    ⟨c⁻¹ * x i₀, by rw [mul_inv_cancel_left₀ hc]; exact eq_const hg x i₀⟩
  have hline := hermForm_line hP F hAH.1 hAH.2.1 hE hρ
  have hGΛ : ∀ a, ∀ x ∈ u₀.Λ, G a x ∈ u.Λ := fun a x hx => by
    obtain ⟨p, q, rfl⟩ := (hΛ x).1 hx
    rw [hG, hF]
    exact (hline a).1 p q
  have hGH : ∀ a x y, hermForm Hm (G a x) (G a y) =
      (((FU.Di i).EF (H.w0 • (a : (FU.Di i).La)) a).natAbs : ℂ) * hermForm Hm₀ x y := fun a x y => by
    obtain ⟨z, rfl⟩ := hall x
    obtain ⟨w, rfl⟩ := hall y
    rw [hG, hG, (hline a).2, hermForm_of_isQuadLattice hg H.d_prime.pos hc hΛ hAH₀.1 hAH₀.2.1 hE₀ hb.2]
  choose φ hφ hφe using fun a => exists_hom_of_linear_scaling_hermForm PC P u₀ u Hm₀ χ₀ Hm χ hAH₀ hAH
    (fun k => (hθ₀ k).2) (fun k => (hθ k).1) (G a) _ (hGΛ a) (hGH a)
  have hφz : ∀ a z, (u₀.ex fun _ => c * z) ≫ φ a = u.ex (F (z • Pe a)) := fun a z => by rw [← hφe, hG]
  have ext : ∀ f f' : PC.A ⟶ P.A, (∀ z, (u₀.ex fun _ => c * z) ≫ f = (u₀.ex fun _ => c * z) ≫ f') → f = f' := by
    intro f f' h
    have hs : Smooth PC.A.hom := PC.isAb.smooth
    have hp : IsProper P.A.hom := P.isAb.proper
    have hr : IsReduced PC.A.left := isReduced_of_smooth_complex _ PC.A.hom hs
    refine ComplexPoints.over_hom_ext_of_complexPoints fun x => ?_
    obtain ⟨x, rfl⟩ := u₀.ex_onto x
    obtain ⟨z, rfl⟩ := hall x
    exact h z
  have hlin : ∀ (s : 𝓞 E) a, φ (s • a) = φ a ≫ t.act.act s := fun s a => ext _ _ fun z => by
    rw [← Category.assoc, hφz, hφz]
    refine Over.OverMorphism.ext (m.cart.1.hom_ext ?_ (by rw [Over.w, Over.w]))
    have e : z • Pe (s • a : lat hP ρ) = fun k => ty k (s : E) * (z • Pe a) k := by
      funext k
      simp only [Submodule.coe_smul, Pi.smul_apply, hP.1, smul_eq_mul]
      ring
    refine (hex _).trans ?_
    rw [e, FU.ex_lin i Pe hP, Over.comp_left, Over.comp_left, Category.assoc]
    erw [m.act s, ← hex]
    rfl
  refine ⟨φ, fun v hv => ⟨hφ, fun a b => ext _ _ fun z => ?_, hlin, fun a => ?_, fun a _ => ?_⟩, fun a z => ?_⟩
  · rw [MonObj.comp_mul, hφz, hφz, hφz, ← u.ex_add, ← map_add, ← smul_add, ← map_add]
    rfl
  · obtain ⟨w, hw, -⟩ := hD₀ v hv
    have := hφ a
    have := hφ (H.rt • a)
    have h₁ := HomLinear.isDiff_comp u₀ u (φ a) (G a) (hφe a) hv hw
    have h₂ := HomLinear.isDiff_comp u₀ u (φ (H.rt • a)) (G _) (hφe _) hv hw
    have e : G (H.rt • a) w = ρ • G a w := by
      obtain ⟨z, rfl⟩ := hall w
      rw [hG, hG, ← map_smul F ρ, smul_comm ρ z, ← period_rt_smul hP a.2]
      rfl
    rw [e] at h₂
    refine ⟨![CMCurveTest.scaleVec ρ (v ≫ φ a)], fun j => by fin_cases j; rfl, ?_⟩
    rw [← hlin]
    simpa using (hD _).unique ⟨HomLinear.isTangent_comp _ hv, h₂⟩
      ⟨isTangent_scaleVec ρ (HomLinear.isTangent_comp _ hv), CMCurveTest.isDiff_scaleVec u h₁ ρ⟩
  · exact lbIso_pow_of_hermForm_pull_eq PC P u₀ u Hm₀ χ₀ Hm χ hAH₀ hAH (fun k => (hθ₀ k).2) (fun k => (hθ k).1)
      (G a) _ (hGΛ a) (hGH a) (φ a) (hφe a)
  · rw [← hex, ← hφz, Over.comp_left, Category.assoc]
end GlobalTheory.PureType
