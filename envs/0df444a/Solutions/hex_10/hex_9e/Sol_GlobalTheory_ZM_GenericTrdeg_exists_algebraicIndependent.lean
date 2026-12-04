-- Prove2me | solution 1 for GlobalTheory.ZM.GenericTrdeg.exists_algebraicIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:05:16.771156+00:00
-- url     : https://prove2.me/submissions/927c4de5-c1de-421a-8e45-56568460d071

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaIdealPrimeAvoidingVariable
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaClosureComponentTrdegGe
import Theorems.hex_48.hex_7c.Thm_GlobalTheory_ZM_GenericTrdeg_exists_hom_of_ker_eq
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_ZM_GenericTrdeg_exists_local_domain
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_inj
import Theorems.hex_c9.hex_65.Thm_GlobalTheory_ZM_GenericTrdeg_exists_factor
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_88.hex_d7.Thm_GlobalTheory_ThetaPrime_exists_prime_independent_ratios
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_01.Thm_GlobalTheory_hasTh_baseChange
import Theorems.hex_bf.hex_2c.Thm_GlobalTheory_hasTh_unique_unit
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.GenericTrdeg
namespace GlobalTheory.ZM.GenericTrdeg
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (n : ℕ), ∀ (g N' : ℕ) (J : Type) (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ : ℕ) (w w' : J) (o : Type) [CommRing o] (b : TBase o (N' ^ 2)) (em : o →+* ℂ) (C : TObj g (N' ^ 2) J b (spMap em) → Prop) (d : ℕ) (F : ThetaFam n em C), ArBase em → GoodClass em C Mat κ w w' d → ∀ (R : Type) [CommRing R] [Algebra o R] (x : Sp R ⟶ F.MM), IsOpenImmersion x → x ≫ F.s = spMap (algebraMap o R) → ∀ (K : Type) [Field K] [Algebra o K] (φ : R →ₐ[o] K), RingHom.ker φ ∈ minimalPrimes R → (∀ z : K, ∃ a b, z = φ a / φ b) → ∃ y : Fin d → K, AlgebraicIndependent o y := by
  intro hL hL2 n g N' J Mat κ w w' o _ b em C d F hA hG R _ _ x hx hxs K _ _ φ hmin hsurj
  have hη : (spMap φ.toRingHom ≫ x) ≫ F.s = spMap (algebraMap o K) := by
    rw [Category.assoc, hxs, spMap_comp]
    congr 1
    exact φ.comp_algebraMap
  obtain ⟨v, hv, hvI⟩ := F.loc K (algebraMap o K) _ hη
  let e : MvPolynomial (Ix g (N' ^ 2)) o →+* K := MvPolynomial.eval₂Hom (algebraMap o K) v
  have hN : N' ≠ 0 := by
    rintro rfl
    have := b.unit.map (algebraMap o K)
    simp at this
  obtain ⟨c₁, hc₁⟩ := hvI.2 ⊥ Ideal.isPrime_bot 0
  set a₁ := 0 + (N' / n) • c₁ with ha₁
  have hva₁ : v a₁ ≠ 0 := hc₁
  obtain ⟨P, a₀, a, hP, hIP, hPp, -, hind⟩ := GlobalTheory.ThetaPrime.exists_prime_independent_ratios hL hL2 g N' J Mat κ w w' o b em C d hA hG
    (RingHom.ker e) a₁ hN (RingHom.ker_isPrime e) (fun G hG => hvI.1 G hG)
    (by simpa [e, RingHom.mem_ker] using hva₁)
  obtain ⟨R', _, _, ρ, ψ, hρ, hψρ, hψ⟩ := exists_local_domain e P hPp
  let β' : o →+* R' := ρ.comp MvPolynomial.C
  let v' : Ix g (N' ^ 2) → R' := fun i => ρ (MvPolynomial.X i)
  have hev : MvPolynomial.eval₂Hom β' v' = ρ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [β', v']
  have hψv : (fun i => ψ (v' i)) = v := by
    funext i
    have := RingHom.congr_fun hψρ (MvPolynomial.X i)
    simpa [e] using this
  have hψβ : ψ.comp β' = algebraMap o K := by
    ext i
    have := RingHom.congr_fun hψρ (MvPolynomial.C i)
    simpa [e, β'] using this
  have hI' : InMM n N' (thIdeal em C) β' v' := by
    refine ⟨fun G hG => ?_, fun q hq i => ?_⟩
    · have : ρ G = 0 := by rw [← RingHom.mem_ker, hρ]; exact hIP hG
      rw [← hev] at this
      exact this
    · obtain ⟨c, hc⟩ := hvI.2 ⊥ Ideal.isPrime_bot i
      refine ⟨c, fun hm => hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (hψ _ ?_))⟩
      rw [congrFun hψv]
      exact hc
  obtain ⟨x', ⟨hx's, hx'v⟩, -⟩ := F.pts R' β' v' hI'
  have hcl : spMap ψ ≫ x' = spMap φ.toRingHom ≫ x := by
    refine (F.pts K (algebraMap o K) v hvI).unique ⟨?_, ?_⟩ ⟨hη, hv⟩
    · rw [Category.assoc, hx's, spMap_comp, hψβ]
    · have := GlobalTheory.hasTh_baseChange hL2 o g N' J b _ _ F.univ R' K ψ x' v' hx'v
      rwa [hψv] at this
  obtain ⟨χ, hχx, hψχ⟩ := exists_factor x x' φ.toRingHom ψ hψ hcl
  let K' := FractionRing R'
  let lam : R' →+* K' := algebraMap R' K'
  have hlam : Function.Injective lam := IsFractionRing.injective R' K'
  have hker : RingHom.ker (lam.comp χ) = RingHom.ker φ.toRingHom := by
    have hle : RingHom.ker (lam.comp χ) ≤ RingHom.ker φ.toRingHom := by
      intro r hr
      rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ hlam] at hr
      rw [RingHom.mem_ker, ← hψχ, RingHom.comp_apply, hr, map_zero]
    exact le_antisymm hle (hmin.2 ⟨RingHom.ker_isPrime _, bot_le⟩ hle)
  obtain ⟨j, hj⟩ := exists_hom_of_ker_eq φ.toRingHom (lam.comp χ) hker hsurj
  have hpt : spMap j ≫ spMap φ.toRingHom ≫ x = spMap lam ≫ x' := by
    rw [← Category.assoc, spMap_comp, hj, ← spMap_comp, Category.assoc, hχx]
  have h1 := GlobalTheory.hasTh_baseChange hL2 o g N' J b _ _ F.univ K K' j _ v hv
  have h2 := GlobalTheory.hasTh_baseChange hL2 o g N' J b _ _ F.univ R' K' lam _ v' hx'v
  rw [hpt] at h1
  obtain ⟨u, hu⟩ := GlobalTheory.hasTh_unique_unit hL hL2 o g N' J b _ _ F.univ K' _ _ _ h1 h2
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a₁, rfl⟩)
      (isUnit_iff_ne_zero.2 ((map_ne_zero j).2 hva₁)))
  have hjβ : j.comp (algebraMap o K) = lam.comp β' := by
    apply spMap_inj
    rw [← spMap_comp, ← hη, ← Category.assoc, hpt, Category.assoc, hx's, spMap_comp]
  have hkP : RingHom.ker (MvPolynomial.eval₂Hom (lam.comp β') (fun i => lam (v' i))) = P := by
    rw [← MvPolynomial.comp_eval₂Hom, hev, ← hρ]
    ext G
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ hlam, RingHom.mem_ker]
  refine ⟨fun i => v (a i) / v a₀, algebraicIndependent_iff.2 fun G hG => hind K' _ _ hkP G ?_⟩
  have h3 := congrArg j hG
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, hjβ, map_zero] at h3
  rw [← h3]
  congr 1
  funext i
  rw [hu, hu, mul_div_mul_left _ _ u.ne_zero, map_div₀]
end GlobalTheory.ZM.GenericTrdeg
