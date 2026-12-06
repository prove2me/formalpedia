-- Prove2me | solution 1 for GlobalTheory.SectionUnif.exists_unif_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:11:43.485263+00:00
-- url     : https://prove2.me/submissions/4c9e2659-a3bb-42f9-ba24-a89d977ac3cf

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegDataPsiOfSectionNonzeroFibres
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibrewiseNonzeroSectionProdAndBaseChange
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraMore
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianGenericFibrePolarizationIso
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_CompleteBaseExpansion_main
import Theorems.hex_65.hex_ce.Thm_GlobalTheory_LN_ega_holds
import Theorems.hex_25.hex_9f.Thm_GlobalTheory_PrimeUnif_exists_cdvr
import Theorems.hex_03.hex_22.Thm_GlobalTheory_PrimeUnif_exists_move
import Theorems.hex_1d.hex_78.Thm_GlobalTheory_PsiScalIn_main_local
import Theorems.hex_4a.hex_7d.Thm_GlobalTheory_SectionUnif_exists_cmp
import Theorems.hex_23.hex_41.Thm_GlobalTheory_SectionUnif_exists_sec_point
import Theorems.hex_02.hex_de.Thm_GlobalTheory_SectionUnif_exists_shift
import Theorems.hex_43.hex_4a.Thm_GlobalTheory_SectionUnif_ne_zero_and_psiCmp
import Theorems.hex_fd.hex_3a.Thm_GlobalTheory_T_exists_isPullDeg_of_comparison
import Theorems.hex_d4.hex_28.Thm_GlobalTheory_T_exists_thetaSection_nonzeroFibres_localRing
import Theorems.hex_1b.hex_de.Thm_GlobalTheory_T_exists_twistedSection_thetaTranslate_coef
import Theorems.hex_64.hex_b2.Thm_GlobalTheory_T_exists_uniformization_data_complete_local_prime
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_T_expansionCoef_mem_adic_pow
import Theorems.hex_9b.hex_8a.Thm_GlobalTheory_T_psiEven_descend_baseChange
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_T_psiScalar_eq_expansionCoef_ratio
import Theorems.hex_32.hex_86.Thm_GlobalTheory_T_psiScalar_mem_of_psi_mem_ideal
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_ThetaScalar_eq_zero_of_sval
import Theorems.hex_e0.hex_56.Thm_GlobalTheory_UnifDescent_exists_unif_of_cmp
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_ValCrit_dvd_of_forall_cdvr
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_a7.hex_47.Thm_GlobalTheory_exists_psiScal
import Theorems.hex_70.hex_36.Thm_GlobalTheory_exists_psi_psiRel
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_uniformisation_dvr_unconditional
import Theorems.hex_b0.hex_5d.Thm_P2M_GlobalTheory_T_tauBimult_of_baseChange__cd2ce5c85906
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.LN GlobalTheory.PsiRing
noncomputable section
open GlobalTheory GlobalTheory.SectionUnif
set_option maxHeartbeats 1600000
theorem solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.LN.admitted R (IsLocalRing.maximalIdeal R) → ∀ (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (P : CP G), IsSemiAbelian G → HypW G P.L.L → GlobalTheory.LN.SplitOver G (IsLocalRing.maximalIdeal R) → ∀ (A : PolAV (Sp (FractionRing R))) (gen : (Over.pullback (jK R)).obj G ≅ A.A), IsMonHom gen.hom → LBIso (A.L.pull gen.hom.left) (P.L.L.pull (pullback.fst G.hom (jK R))) → (∃ (σ : LB.Sec P.L.L) (k : P.L.L.ι), σ.f k ≠ 0) → ∃ (D : DegData R (IsLocalRing.maximalIdeal R)) (U : Unif (IsLocalRing.maximalIdeal R) D A G), U.LG = P.L ∧ U.gen = gen := by
  intro R _ _ _ hR G _ _ P hS hW hsp A gen hgen hA ⟨θ, k, hθ⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := GlobalTheory.allSixLaws
  have := hR.1.1
  have := hR.1.2.2.1
  have := hR.2.2.1
  have hI : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hpi : IsPrincipalIdealRing (R ⧸ IsLocalRing.maximalIdeal R) := by
    letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
    infer_instance
  obtain ⟨D, U, rfl, rfl⟩ := GlobalTheory.T.exists_uniformization_data_complete_local_prime h₁ h₂ h₃ ega_holds GlobalTheory.uniformisation_dvr_unconditional R _ hR hpi G P hS hW hsp
    A gen hgen hA
  obtain ⟨σ, y, hy⟩ := exists_sec_point U θ k hθ
  obtain ⟨f, hf, -⟩ := CompleteBaseExpansion.main h₁ h₂ ega_holds R _ hR.1 hI D A G U 1 σ
  obtain ⟨V, _, _, _, φ, hV, hφ, hc⟩ := PrimeUnif.exists_cdvr R (IsLocalRing.maximalIdeal R)
  obtain ⟨D', A', G', _, _, F, U₀, U', hU', ⟨C⟩⟩ := exists_cmp hR.1 U hW hsp hA V φ hV hφ hc
  obtain ⟨hne, hps⟩ := ne_zero_and_psiCmp h₁ h₂ hV hφ C hU' σ f hf y hy
  obtain ⟨psi, h, hrel⟩ := exists_psi_psiRel h₁ h₂ R D f hne
  let E : DegPre R := withPsi D psi h
  have hrelE : PsiRel E (𝟙_ _) f := hrel
  obtain ⟨hrig, gam, hgam, hpsi⟩ := hps psi h hrel
  have hev : E.PsiEven :=
    GlobalTheory.T.psiEven_descend_baseChange h₁.globalFns R V φ E D'.toPre C.β C.v C.xe C.pbB C.v_gen C.c_pr gam hgam hpsi D'.psi_even
  have hbi : E.TauBimult :=
    GlobalTheory.T.tauBimult_of_baseChange' h₁.globalFns R V φ E D'.toPre C.β C.v C.xe C.pbB C.v_gen C.c_pr hrig gam hgam hpsi D'.tau_bimult
  obtain ⟨hD, hD₁, hD₂, hD₃⟩ :=
    GlobalTheory.T.exists_isPullDeg_of_comparison R V φ E D'.toPre C.β C.v C.xe C.pbB C.v_gen C.c_pr hrig gam hgam hpsi hbi
  obtain ⟨ga, a, hSc⟩ := exists_psiScal R E
  obtain ⟨th, hth, hmul⟩ := GlobalTheory.T.exists_thetaSection_nonzeroFibres_localRing h₂.secTwist R D
  obtain ⟨q, hq⟩ := hmul (f 0)
  choose b hb using fun χ : D.X => GlobalTheory.T.exists_twistedSection_thetaTranslate_coef R D th hmul χ (ga χ) (hSc χ).1 (f χ)
  have hab : ∀ χ, algebraMap R (FractionRing R) q * (a χ).val = algebraMap R (FractionRing R) (b χ) := fun χ =>
    GlobalTheory.T.psiScalar_eq_expansionCoef_ratio R E ga a f th hSc hrelE hth χ q (b χ) hq (hb χ)
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hne 0
    refine hj (ThetaScalar.eq_zero_of_sval D.P.isLB _ (fun z J hJ => ?_) j)
    rw [hq _ _ z J hJ, Geo.Tor.cst, map_zero, gs_eq _ _ ⊤ trivial, map_zero, map_zero, MulZeroClass.zero_mul]
  have hW' : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (g : R →+* W), CDvr W → Function.Injective g →
      (IsLocalRing.maximalIdeal W).comap g = IsLocalRing.maximalIdeal R → ∀ χ : D.X, χ ≠ 0 →
      ∃ m ∈ IsLocalRing.maximalIdeal W, g (b χ) = g q * m := fun W _ _ _ g hW₁ hg hgc χ hχ => by
    obtain ⟨D₁, A₁, G₁, _, _, F₁, U₁, U₂, hU₁, ⟨C₁⟩⟩ := exists_cmp hR.1 U hW hsp hA W g hW₁ hg hgc
    obtain ⟨-, gam₁, hgam₁, hpsi₁⟩ := (ne_zero_and_psiCmp h₁ h₂ hW₁ hg C₁ hU₁ σ f hf y hy).2 psi h hrel
    obtain ⟨x, rfl⟩ := C₁.xe.surjective χ
    exact GlobalTheory.T.psiScalar_mem_of_psi_mem_ideal R W g E D₁.toPre C₁.β C₁.v C₁.xe C₁.pbB C₁.v_gen C₁.c_pr gam₁ hgam₁ hpsi₁ ga a hSc x _
      (D₁.psi_pos x fun h0 => hχ (by rw [h0, map_zero])) _ q (hab _)
  have hdiv : ∀ χ : D.X, χ ≠ 0 → ∃ r ∈ IsLocalRing.maximalIdeal R, b χ = q * r := fun χ hχ => by
    obtain ⟨r, hr⟩ := ValCrit.dvd_of_forall_cdvr R (b χ) q hq0 fun W _ _ _ g hW₁ hg hgc =>
      (hW' W g hW₁ hg hgc χ hχ).elim fun m hm => ⟨m, hm.2⟩
    obtain ⟨m, hm₁, hm₂⟩ := hW' V φ hV hφ hc χ hχ
    rw [hr, map_mul] at hm₂
    refine ⟨r, hc.le (Ideal.mem_comap.2 ?_), hr⟩
    rwa [mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 hq0) hm₂]
  have hin : ∀ (χ : D.X) (J : Ideal R) (r : R), r ∈ J → b χ = q * r → E.PsiIn χ J := fun χ J r hJ e =>
    (PsiScalIn.main_local E ga a hSc χ J).2 ⟨r, hJ, mul_left_cancel₀
      ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hq0) (((map_mul _ q r).symm.trans (congrArg _ e.symm)).trans (hab χ).symm)⟩
  obtain ⟨c, hcs⟩ := exists_shift (IsLocalRing.maximalIdeal R) hq0
  let Dd : DegData R (IsLocalRing.maximalIdeal R) :=
    ⟨E, hev, hbi, fun χ hχ => (hdiv χ hχ).elim fun r hr => hin χ _ r hr.1 hr.2, fun n => by
      classical
      obtain ⟨s, hs⟩ := GlobalTheory.T.expansionCoef_mem_adic_pow R _ hI D A G U σ f th hf hth (n + c)
      refine (insert 0 s).finite_toSet.subset fun χ hχ => ?_
      by_contra hn
      rw [Finset.mem_coe, Finset.mem_insert, not_or] at hn
      obtain ⟨r, -, hr⟩ := hdiv χ hn.1
      exact hχ (hin χ _ r (hcs n r (hr ▸ Ideal.pow_le_pow_right (Nat.le_succ _) (hs χ hn.2 _ _ (hb χ)))) hr)⟩
  have := hV.1
  have hB : AdmBase V (IsLocalRing.maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hV.2.1⟩
  obtain ⟨U₂, C₂, hD₄, eP, eg, k₁, k₂, k₃⟩ := PrimeUnif.exists_move psi h C hD Dd.toPre rfl hD₁ hD₂ hD₃
  obtain ⟨U₁, -, hU₁, -⟩ := GlobalTheory.UnifDescent.exists_unif_of_cmp h₁ h₂ ega_holds R V _ _ hR.1 hB hI φ hφ C.map_le Dd D' A A'
    G _ U₂ U' U₀ _ C₂ hD₄ hU' k₁ k₂ k₃
  exact ⟨Dd, U₁, hU₁.2.1.symm.trans (congrArg CP.L eP), hU₁.1.symm.trans eg⟩
