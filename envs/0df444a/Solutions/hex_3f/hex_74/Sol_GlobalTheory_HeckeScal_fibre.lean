-- Prove2me | solution 1 for GlobalTheory.HeckeScal.fibre
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:02:53.990926+00:00
-- url     : https://prove2.me/submissions/32c45e7b-b29a-4456-ad0e-98179fceb6b8

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_48.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKernelOfGeometricFibresReducedBaseStatement
import Definitions.hex_d7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBaseStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRigidifiedThetaIsoBaseChangeStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChangeStatement
import Definitions.hex_22.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMapStatement
import Definitions.hex_eb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMapStatement
import Definitions.hex_bf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
import Definitions.hex_49.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValuesStatement
import Definitions.hex_c3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValueStatement
import Definitions.hex_35.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PullConstantToPointEqRingImageStatement
import Definitions.hex_a9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamily
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_8e.hex_cc.Thm_GlobalTheory_Frames_NonzeroGenerates_scal_one
import Theorems.hex_5c.hex_d2.Thm_GlobalTheory_Frames_NonzeroGenerates_secNZ_pull
import Theorems.hex_97.hex_b6.Thm_GlobalTheory_Frames_secGen_of_secNZ
import Theorems.hex_fa.hex_07.Thm_GlobalTheory_Frames_secNZ_of_secGen
import Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_HeckeScal_absNorm_pow_pos
import Theorems.hex_6e.hex_5c.Thm_GlobalTheory_HeckeScal_appLE_eq_of_sv
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_HeckeScal_appLE_ne_zero_of_sv
import Theorems.hex_f1.hex_54.Thm_GlobalTheory_HeckeScal_card_tors_mul
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_HeckeScal_card_tors_pos
import Theorems.hex_11.hex_ae.Thm_GlobalTheory_HeckeScal_exists_ratPt_sv_ne_zero
import Theorems.hex_23.hex_24.Thm_GlobalTheory_HeckeScal_mulPull_baseChange
import Theorems.hex_6b.hex_56.Thm_GlobalTheory_HeckeScal_rigIso_baseChange
import Theorems.hex_e7.hex_88.Thm_GlobalTheory_HeckeScal_sv_of_pull
import Theorems.hex_c2.hex_ba.Thm_GlobalTheory_HeckeScal_translT_comp_can
import Theorems.hex_a9.hex_cf.Thm_GlobalTheory_T_existsUnique_scaledBaseChange_fibreSection
import Theorems.hex_8f.hex_31.Thm_GlobalTheory_T_heckeKernel_sum_eq_card_torsion_mul_trace
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ThetaTrace_sv_smul
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeScal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
theorem solution {c : Coeff l} {P : Ideal (𝓞 E)} {p i n : ℕ} {T : Type} [CommRing T] [Algebra c.F T]
    {y : FrPt Xo c T} {x' : Sp T ⟶ Xo.X} {Ψ : Gx y.x ⟶ Gx x'} {σ : Fin n → (Over.mk y.x ⟶ Xo.univ.t.G)}
    {s₀ : LB.Sec (PPx x')} (hadm : admitted l P p) (hfam : IsHeckeFam P p i Ψ) (hlist : IsListed Ψ σ)
    (hgen : SecGen x' s₀) {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ ((p : ℤ) ^ 2))}
    (hβ : IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ _ β)
    {s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x))}
    (hs₁ : IsMulPull Xo.univ.t.G Xo.univ.t.PP p y.s s₁)
    {t t₀ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x))}
    (ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx y.x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
        sv Xo.univ.t.G Xo.univ.t.PP t r z J = (val β r z J).val *
          ∑ j, ((val β (r ≫ (translT Xo.univ.t.G (σ j)).left) z J)⁻¹).val *
            sv Xo.univ.t.G Xo.univ.t.PP s₁ (r ≫ (translT Xo.univ.t.G (σ j)).left) z J ∧
        sv Xo.univ.t.G Xo.univ.t.PP t₀ r z J =
          sv Xo.univ.t.G Xo.univ.t.PP s₀ (r ≫ Ψ) z J * (val β r z J).val)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (χ : T →ₐ[c.F] Ω) (y₁ : FrPt Xo c Ω)
    (x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx y₁.x ⟶ Gx x₁') (s' : LB.Sec (PPx x₁')) (hFr : FrMap χ y y₁)
    (hΨ₁ : IsFib χ.toRingHom Ψ Ψ₁) (hth : IsThGen x₁' s')
    (htr : IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ₁ p y₁.s s') :
    n / Ideal.absNorm P ^ i ≠ 0 ∧ ∃ (α' : Ω) (s₀₁ : LB.Sec (PPx x₁')), SecBC χ.toRingHom 1 x' x₁' s₀ s₀₁ ∧
      (∀ j, s'.f j = scal x₁' α' j * s₀₁.f j) ∧
      (∀ w : Sp Ω ⟶ Gx y.x, w ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = spMap χ.toRingHom →
        ∀ j (hj : ⊤ ≤ w ⁻¹ᵁ (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).U j),
          (w.appLE _ ⊤ hj).hom (t.f j) =
            toΓ Ω (((n / Ideal.absNorm P ^ i : ℕ) : Ω) * α') * (w.appLE _ ⊤ hj).hom (t₀.f j)) ∧
      ∃ (j : (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).ι) (w : Sp Ω ⟶ Gx y.x) (hj : ⊤ ≤ w ⁻¹ᵁ (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).U j),
        w ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = spMap χ.toRingHom ∧ (w.appLE _ ⊤ hj).hom (t₀.f j) ≠ 0 := by
  have hB : Out.SecBaseChangeSt := GlobalTheory.abelianSchemeLaws_all.1.secBaseChange
  have hp : 0 < p := hadm.2.2.1.pos
  obtain ⟨-, -, pm, pms, pmf, pmv⟩ := hFr
  obtain ⟨pm₁, pm', hpm, hpm', hc, hf⟩ := id hΨ₁
  obtain rfl : pm = pm₁ := GlobalTheory.HeckeFrCompare.gx_ext (by rw [pmf, hpm.2.2]) (by rw [pms, hpm.2.1])
  have hsy := sv_of_pull pm pms pmv
  obtain ⟨hker, hisog⟩ := hfam.2.2.2.2 Ω χ.toRingHom y₁.x x₁' Ψ₁ hΨ₁
  obtain ⟨e, he⟩ := hlist Ω χ.toRingHom y₁.x x₁' Ψ₁ hΨ₁
  obtain ⟨β₁, hβ₁, hvβ⟩ := rigIso_baseChange χ.toRingHom hpm hpm' hc hf hβ
  obtain ⟨s₁₁, hs₁₁, hvs⟩ := mulPull_baseChange χ.toRingHom hpm hsy hs₁
  have heps := GlobalTheory.T.heckeKernel_sum_eq_card_torsion_mul_trace E H Dw l Xo Ω y₁.x x₁' Ψ₁ p n y₁.s s' β₁ s₁₁ e hisog hth htr hβ₁ hs₁₁
  haveI : Finite (transKer Xo.univ.t.G Ψ₁) := Finite.of_equiv _ e
  have hm := card_tors_mul hp hker e
  have hmpos := card_tors_pos (C := transKer Xo.univ.t.G Ψ₁) (p := p)
  have hmeq : Nat.card {a // a ∈ transKer Xo.univ.t.G Ψ₁ ∧ a ^ p = 1} = n / Ideal.absNorm P ^ i := by
    rw [← hm, Nat.mul_div_cancel _ (absNorm_pow_pos hadm)]

  obtain ⟨s₀₁, hs₀₁, -⟩ := GlobalTheory.T.existsUnique_scaledBaseChange_fibreSection E H Dw l Xo T Ω χ.toRingHom 1 x' x₁' hpm'.1 s₀
  have hg₀₁ : SecGen x₁' s₀₁ := GlobalTheory.Frames.secGen_of_secNZ hB E H Dw l Xo Ω x₁' s₀₁
    (NonzeroGenerates.secNZ_pull hpm'.1 hs₀₁ (GlobalTheory.Frames.secNZ_of_secGen hB E H Dw l Xo T x' s₀ hgen))
  have hv₀ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x₁') (z : Z) (J), Good Xo.univ.t.PP.L z J →
      sv Xo.univ.t.G Xo.univ.t.PP s₀₁ r z J = sv Xo.univ.t.G Xo.univ.t.PP s₀ (r ≫ pm') z J := by
    obtain ⟨pmB, sB, fB, vB⟩ := hs₀₁
    obtain rfl : pmB = pm' := GlobalTheory.HeckeFrCompare.gx_ext (by rw [fB, hpm'.2.2]) (by rw [sB, hpm'.2.1])
    exact sv_of_pull pmB sB fun j hj => by
      have := vB j hj
      erw [NonzeroGenerates.scal_one, _root_.one_mul] at this
      exact this
  obtain ⟨α', hα', -⟩ := hg₀₁ s'

  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx y₁.x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
      sv Xo.univ.t.G Xo.univ.t.PP t (r ≫ pm) z J = ((n / Ideal.absNorm P ^ i : ℕ) : Z.presheaf.stalk z) *
        gs (r ≫ (fst (Over.mk y₁.x) Xo.univ.t.G).left) z ⊤ (toΓ Ω α') *
          sv Xo.univ.t.G Xo.univ.t.PP t₀ (r ≫ pm) z J := by
    intro Z r z J hJ
    obtain ⟨h1, h2⟩ := ht Z (r ≫ pm) z J hJ
    have hsum : ∑ j, ((val β ((r ≫ pm) ≫ (translT Xo.univ.t.G (σ j)).left) z J)⁻¹).val *
        sv Xo.univ.t.G Xo.univ.t.PP s₁ ((r ≫ pm) ≫ (translT Xo.univ.t.G (σ j)).left) z J =
        (Nat.card {a // a ∈ transKer Xo.univ.t.G Ψ₁ ∧ a ^ p = 1} : Z.presheaf.stalk z) *
          sv Xo.univ.t.G Xo.univ.t.PP s' (r ≫ Ψ₁) z J := by
      rw [heps Z r z J hJ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e₁ : (r ≫ pm) ≫ (translT Xo.univ.t.G (σ j)).left = (r ≫ (translT Xo.univ.t.G (e j).1).left) ≫ pm := by
        rw [Category.assoc, Category.assoc, translT_comp_can χ.toRingHom (σ j) (e j).1 hpm (he j)]
      rw [e₁, ← hvβ _ _ z J hJ, ← hvs _ _ z J hJ]
    have hs' := sv_smul (A := Xo.univ.t.G) (L := Xo.univ.t.PP) (T := Over.mk x₁') (a := toΓ Ω α') hα' (r ≫ Ψ₁) z hJ
    have h0 : sv Xo.univ.t.G Xo.univ.t.PP s₀ ((r ≫ pm) ≫ Ψ) z J = sv Xo.univ.t.G Xo.univ.t.PP s₀₁ (r ≫ Ψ₁) z J := by
      rw [hv₀ _ _ z J hJ, Category.assoc, Category.assoc, hc]
    rw [h1, h2, hsum, hs', h0, hmeq, Category.assoc, hf]
    ring
  refine ⟨(Nat.pos_of_ne_zero (by rw [← hmeq]; exact hmpos.ne')).ne', α', s₀₁, hs₀₁, hα', ?_, ?_⟩
  · intro w hw j hj
    let b : Over.mk y₁.x ⟶ Xo.univ.t.G := Over.homMk (w ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) (by
      show (w ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) ≫ Xo.univ.t.G.hom = y₁.x
      rw [Category.assoc, GlobalTheory.HeckeFrCompare.snd_hom, reassoc_of% hw, hpm.1])
    have hw₁f : (lift (𝟙 (Over.mk y₁.x)) b).left ≫ (fst (Over.mk y₁.x) Xo.univ.t.G).left = 𝟙 _ :=
      GlobalTheory.HeckeFrCompare.lift_l_fst _ _
    have hw₁ : (lift (𝟙 (Over.mk y₁.x)) b).left ≫ pm = w := GlobalTheory.HeckeFrCompare.gx_ext
      (by rw [Category.assoc, hpm.2.2, reassoc_of% hw₁f]; exact hw.symm)
      (by rw [Category.assoc, hpm.2.1, GlobalTheory.HeckeFrCompare.lift_l_snd]; rfl)
    refine appLE_eq_of_sv w t t₀ _ (fun z J hJ => ?_) j hj
    rw [← hw₁, hv _ _ z J hJ, hw₁f, map_mul, gs_mul (𝟙 (Sp Ω)) z ⊤ trivial, map_natCast]
    congr 2
    rw [gs_eq (𝟙 (Sp Ω)) z ⊤ trivial, map_natCast, map_natCast]
  · obtain ⟨w', hw'f, hw'nz⟩ := exists_ratPt_sv_ne_zero (hg₀₁ : IsThGen x₁' s₀₁)
    let b' : Over.mk x₁' ⟶ Xo.univ.t.G := Over.homMk (w' ≫ (snd (Over.mk x₁') Xo.univ.t.G).left) (by
      show (w' ≫ (snd (Over.mk x₁') Xo.univ.t.G).left) ≫ Xo.univ.t.G.hom = x₁'
      rw [Category.assoc, GlobalTheory.HeckeFrCompare.snd_hom, reassoc_of% hw'f])
    obtain ⟨a, ha⟩ := hisog.2.2.1 b'
    have hb' : (lift (𝟙 (Over.mk x₁')) b').left = w' := GlobalTheory.HeckeFrCompare.gx_ext
      (by rw [GlobalTheory.HeckeFrCompare.lift_l_fst, hw'f]; rfl) (by rw [GlobalTheory.HeckeFrCompare.lift_l_snd]; rfl)
    have hr₁ : (lift (𝟙 (Over.mk y₁.x)) a).left ≫ Ψ₁ = w' := ha.trans hb'
    obtain ⟨z⟩ : Nonempty (Sp Ω) := ⟨show PrimeSpectrum Ω from ⟨⊥, Ideal.isPrime_bot⟩⟩
    choose I hI using fun ψ : Sp Ω ⟶ Xo.univ.t.G.left => exists_chart Xo.univ.t.PP.isLB (ψ z)
    have hJ : Good Xo.univ.t.PP.L z I := hI
    have hwq : ((lift (𝟙 (Over.mk y₁.x)) a).left ≫ pm) ≫ (fst (Over.mk y.x) Xo.univ.t.G).left =
        spMap χ.toRingHom := by
      rw [Category.assoc, hpm.2.2, GlobalTheory.HeckeFrCompare.lift_l_fst_assoc]; exact Category.id_comp _
    have hne : sv Xo.univ.t.G Xo.univ.t.PP t₀ ((lift (𝟙 (Over.mk y₁.x)) a).left ≫ pm) z I ≠ 0 := by
      rw [(ht _ _ z I hJ).2, Category.assoc, ← hc, ← Category.assoc, ← hv₀ _ _ z I hJ, hr₁]
      intro h0
      exact hw'nz z I hJ (by simpa using congrArg (· * ((val β ((lift (𝟙 (Over.mk y₁.x)) a).left ≫ pm) z I)⁻¹).val) h0)
    obtain ⟨j, hj, hne'⟩ := appLE_ne_zero_of_sv _ t₀ z I hJ hne
    exact ⟨j, _, hj, hwq, hne'⟩
