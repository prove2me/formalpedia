-- Prove2me | solution 1 for GlobalTheory.DivLevel.harmonicValue_translate_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:12:37.048484+00:00
-- url     : https://prove2.me/submissions/4feadc25-8173-4fd4-8fe8-93ca2d517345

import Mathlib
import Definitions.hex_28.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueTranslateAny
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateL
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicValueTranslateDivisorLevelIntegralChart
import Theorems.hex_f0.hex_92.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_HarmInvA_coeff_eq_of_psJet
import Theorems.hex_78.hex_c4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_glob
import Theorems.hex_73.hex_58.Thm_GlobalTheory_ChartCmp_FrameRatio_psJet_surj
import Theorems.hex_dc.hex_dd.Thm_GlobalTheory_ColumnSplit_val_eq_zero_of_pow_eq_one
import Theorems.hex_26.hex_ae.Thm_GlobalTheory_DivLevel_alphaForm_at_point_dvd
import Theorems.hex_bb.hex_04.Thm_GlobalTheory_DivLevel_val_nonneg_of_isIntegral
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_fa.hex_22.Thm_GlobalTheory_GermBasic_psJet_sum
import Theorems.hex_b7.hex_79.Thm_GlobalTheory_OneColTranslate_oneColumn_translate
import Theorems.hex_fc.hex_6d.Thm_GlobalTheory_OneOrder_exists_jetAt
import Theorems.hex_52.hex_bb.Thm_GlobalTheory_OneOrder_harmonic_value_at
import Theorems.hex_02.hex_a0.Thm_GlobalTheory_OneOrder_jetAt_smul
import Theorems.hex_eb.hex_fd.Thm_GlobalTheory_OneOrder_psJet_of_box
import Theorems.hex_3c.hex_20.Thm_GlobalTheory_OneOrder_translate_eq_box
import Theorems.hex_6f.hex_9c.Thm_GlobalTheory_OneOrder_val_prod_eq_zero
import Theorems.hex_9a.hex_b2.Thm_GlobalTheory_PowGerm_BoxGerm_psJet_boxSer
import Theorems.hex_a1.hex_05.Thm_GlobalTheory_PowGerm_frame1St_holds
import Theorems.hex_20.hex_95.Thm_GlobalTheory_PowGerm_nabJet
import Theorems.hex_c1.hex_58.Thm_GlobalTheory_PtTie_evI_eq_thExpr_ext
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.DivLevel
open GlobalTheory.ConjPull GlobalTheory.OneOrder GlobalTheory.AlphaForm
set_option maxHeartbeats 1600000
theorem harmonicValue_translate_dvd_unit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (nab : NabV Xo c), IsNab Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y) (P : PELUnif (maximalIdeal T.V) C.I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (n : ℕ) (D' : DegData T.V (maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (maximalIdeal T.V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) [Module (𝓞 E) D'.toPre.X] (oD' : D'.toPre.OAct (𝓞 E)), (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) → (∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a) → ∀ (α : 𝓞 E) (N : ℕ), N ∣ l.M → α * star α = (N : 𝓞 E) → l.Mb ≤ Ideal.span {star α} → ∀ (θ : Fam D'.toPre F 1) (θα : Fam D'.toPre F (1 * N)), ThFrame D' ϖ F θ → PullAl D' F oD' α 1 N θ θα → ∀ (p : QkPt D'.toPre F (1 * N)) (w : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F p.g.b) (DegPre.lineε (1 * N)))) (ζ : F) (x : TFK (R := T.V) F ⟶ A'.A) (t₀ t : Fam D'.toPre F (1 * N)) (q : ℕ) (e : 1 * N = q) (_ : N = q) (σ' : U'.toUnifPre.SecGF F q) (h : PS F n (chD C.ch)), w.IsGen → FinOrd D' F (1 * N) p w ζ → QkToAkU U'.toUnifPre F (1 * N) p x → PhiRel D'.toPre F (1 * N) p w θα t₀ → Fam.IsSmul D'.toPre F ζ t₀ t → U'.toUnifPre.ExpandsG F q σ' (PowGerm.famCast (Dp := D'.toPre) (F := F) e t) → IsGermN P C.xT C.actT C.eT C.wPT pG PU.toUnifPowOf F q σ' h → (∀ k, x ≫ pA.pr k ≫ P.oA.act (star α) = 1) → letI := io.toAlgebra; ∃ (xx : Fin n → Dw.La) (u : F), v u = 0 ∧ ∀ (a : ((E →+* ℂ) × ℕ → ℕ)) (Pp : MvPolynomial (LtN Dw n) c.F), Pp ∈ harmA c a n → ∀ f, IsThRule Xo c nab xx Pp f → nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 q h (fun ℓ : LtN Dw n => ℓ.2.2) (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i)) (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) = u * algebraMap T.Fr F (io (nrm Dw c a α) * evI y f) := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro nab hnab T io y C P htors ϖ hϖ F _ _ _ _ _ _ v hv n D' A' G' _ _ pD pA pG U' PU _ oD' hx ho
    α N hN hα hMb θ θα hθ hθα p w ζ x t₀ t q e₀ hNq σ' h hw hfo hq hphi hsm hexp hgerm hkill
  subst hNq
  have hodd : Odd N := Odd.of_dvd_nat l.odd hN
  letI := io.toAlgebra
  letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  let φ : T.Fr →ₐ[c.F] F := { algebraMap T.Fr F with commutes' := fun _ => rfl }
  have hφ : φ.toRingHom = algebraMap T.Fr F := rfl
  have hM : 1 ≤ N := hodd.pos
  obtain ⟨yF, hyF⟩ := GlobalTheory.FramedBaseChange.exists_frMap GlobalTheory.firstFiveLaws.1 E H Dw l Xo c T.Fr F φ y.1
  obtain ⟨τ, hτ, hEL, -⟩ := frame1St_holds E H T.V C.I.G P (chD C.ch) C.FT C.actT C.ph1T C.ph2T C.syT C.adT C.tgT C.xT
    C.eT C.wPT C.chartT C.frameT C.primT
  obtain ⟨θ₁, θα₁, hθ₁, hθα₁, hone⟩ := GlobalTheory.OneColTranslate.oneColumn_translate E H Dw l Xo c T io y.1 C.I P ϖ hϖ F φ hφ
    yF hyF α N hodd hα
  obtain ⟨u, p₁, w₁, ζ₁, r₀, r, σ₁, S, hu, hS, htS, hcol⟩ := translate_eq_box E H Dw l Xo c T io y C P htors ϖ hϖ F v hv
    n D' A' G' pD pA pG U' PU oD' hx ho α N hM hα θ₁ θα₁ hθ₁ hθα₁ θ θα hθ hθα p w ζ x t₀ t N (one_mul _) hw hfo hq
    hphi hsm
  rw [htS] at hexp
  have hone' := fun i => hone (p₁ i) (w₁ i) (ζ₁ i) (x ≫ pA.pr i) (r₀ i) (r i) (σ₁ i) (hcol i).1 (hcol i).2.1
    (hcol i).2.2.1 (by rw [Category.assoc]; exact hkill i) (hcol i).2.2.2.1 (hcol i).2.2.2.2.1 (hcol i).2.2.2.2.2
  choose u₁ b hs σ₀ hu₁ hb htp htie hσ using hone'
  obtain ⟨xx, Fs, hFs, hal⟩ := alphaForm_at_point_dvd E H Dw l Xo c nab hnab F yF α N hN hα hMb n b hs hb htp
  refine ⟨xx, u * ∏ i, u₁ i, ?_, fun a Pp hPp f hf' => ?_⟩
  · rw [v.map_mul, hu, zero_add]
    refine val_prod_eq_zero v _ _ fun i => ?_
    obtain ⟨m, hm, hm'⟩ := hu₁ i
    exact ColumnSplit.val_eq_zero_of_pow_eq_one v hm hm'
  · set m := Pp.totalDegree with hm
    choose a₀ ha₀ using fun i => exists_jetAt P.U.toUnifPre F (κ := Fin 1 × Fin (chD C.ch)) C.xT m (τ m) (hτ m) N (σ₀ i)
    choose a₁ ha₁ using fun i => exists_jetAt P.U.toUnifPre F (κ := Fin 1 × Fin (chD C.ch)) C.xT m (τ m) (hτ m) N (σ₁ i)
    choose f₀ hf₀ using fun i => GlobalTheory.ChartCmp.FrameRatio.psJet_surj m (a₀ i)
    have ha : ∀ i, a₁ i = algebraMap F _ (u₁ i) * a₀ i := fun i =>
      jetAt_smul P.U.toUnifPre F m (C.xT m) (τ m) N (σ₀ i) (σ₁ i) (u₁ i) _ _ (hσ i) (ha₀ i) (ha₁ i)
    have hj := psJet_of_box P C.actT C.xT C.eT C.wPT τ hτ hEL n D' A' G' pD pA pG U' PU F N hM m σ₁ _ a₁ σ' S u h
      (fun i => (hcol i).2.2.2.2.2) ha₁ hS hexp hgerm
    have hj' : psJet m h = psJet m (∑ _i : Fin 1, (u * ∏ i, u₁ i) • boxSer f₀) := by
      rw [GermBasic.psJet_sum, Fin.sum_univ_one, BoxGerm.psJet_boxSer, hj]
      simp only [ha, hf₀, map_mul, AlgHom.commutes, Finset.prod_mul_distrib, map_prod, _root_.mul_assoc]
    have h1 := harmonic_value_at E H Dw l Xo c nab hnab T io y C P τ hEL F φ hφ yF hyF N n m σ₀ hs f₀ htie
      (fun i => by rw [hf₀]; exact ha₀ i) a Pp hPp le_rfl
    have h2 := hal a Pp hPp
    have h3 : algebraMap T.Fr F (evI y f) = thExpr Xo c nab yF Pp Fs := by
      first
        | exact GlobalTheory.PtTie.evI_eq_thExpr_ext (chartIndep2_of_glob GlobalTheory.firstFiveLaws.1.globalFns) E H Dw l Xo c nab hnab T
            io y F φ hφ yF hyF a n xx Pp hPp Fs hFs f hf'
        | exact GlobalTheory.PtTie.evI_eq_thExpr_ext E H Dw l Xo c nab hnab T io y F φ hφ yF hyF a n xx Pp hPp Fs hFs f hf'
    have h0 := nabJet T.Fr (chD C.ch) (𝓞 E) C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 N n
      (LtN Dw n) (fun ℓ : LtN Dw n => ℓ.2.2)
      (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i))
    have h4 := h0.2.1 (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) (Fin 1) (fun _ => u * ∏ i, u₁ i)
      (fun _ => boxSer f₀)
    have hdeg : (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp).totalDegree ≤ m :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    have h5 := h0.1 (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) h _
      fun e he => HarmInvA.coeff_eq_of_psJet hj' (he.trans hdeg)
    rw [h5, h4, Fin.sum_univ_one, map_mul, h3]
    congr 1
    exact h1.symm.trans h2
end GlobalTheory.DivLevel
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.DivLevel
open GlobalTheory.ConjPull GlobalTheory.OneOrder GlobalTheory.AlphaForm
set_option maxHeartbeats 1600000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (nab : NabV Xo c), IsNab Xo c nab → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (P : PELUnif (IsLocalRing.maximalIdeal T.V) C.I.G), P.TorsionIso → CharZero (IsLocalRing.ResidueField T.V) → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (n : ℕ) (D' : DegData T.V (IsLocalRing.maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (IsLocalRing.maximalIdeal T.V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U) [Module (𝓞 E) D'.toPre.X] (oD' : D'.toPre.OAct (𝓞 E)), (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) → (∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a) → ∀ (α : 𝓞 E) (N : ℕ), N ∣ l.M → α * star α = (N : 𝓞 E) → l.Mb ≤ Ideal.span {star α} → ∀ (θ : Fam D'.toPre F 1) (θα : Fam D'.toPre F (1 * N)), ThFrame D' ϖ F θ → PullAl D' F oD' α 1 N θ θα → ∀ (p : QkPt D'.toPre F (1 * N)) (w : LB.Gen (LB.LinComb D'.toPre.P.L (DegPre.lineφ D'.toPre F p.g.b) (DegPre.lineε (1 * N)))) (ζ : F) (x : TFK (R := T.V) F ⟶ A'.A) (t₀ t : Fam D'.toPre F (1 * N)) (σ' : U'.toUnifPre.SecGF F (1 * N)) (h : PS F n (chD C.ch)), w.IsGen → ζ ≠ 0 → FinOrd D' F (1 * N) p w ζ → QkToAkU U'.toUnifPre F (1 * N) p x → PhiRel D'.toPre F (1 * N) p w θα t₀ → Fam.IsSmul D'.toPre F ζ t₀ t → U'.toUnifPre.ExpandsG F (1 * N) σ' t → IsGermN P C.xT C.actT C.eT C.wPT pG PU.toUnifPowOf F (1 * N) σ' h → (∀ k, x ≫ pA.pr k ≫ P.oA.act (star α) = 1) → letI := io.toAlgebra; ∀ (a : (E →+* ℂ) × ℕ → ℕ) (Pp : MvPolynomial (LtN Dw n) c.F), Pp ∈ harmA c a n → ∃ (xx : Fin n → Dw.La) (u : F), 0 ≤ v u ∧ ∀ f, IsThRule Xo c nab xx Pp f → nabValN C.ch.B F (MvPowerSeries.map (algebraMap T.Fr F) C.ch.h) H.w0 (1 * N) h (fun ℓ : LtN Dw n => ℓ.2.2) (fun (ℓ : LtN Dw n) i => algebraMap T.Fr F (C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩ i)) (MvPolynomial.map ((algebraMap T.Fr F).comp io) Pp) = u * algebraMap T.Fr F (evI y f) := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro nab hnab T io y C _ P htors _ ϖ hϖ Q _ F _ _ _ _ _ _ v hv n D' A' G' _ _ pD pA pG U' PU _ oD' hx ho
    α N hN hα hMb θ θα hθ hθα p w ζ x t₀ t σ' h hw _ hfo hq hphi hsm hexp hgerm hkill a Pp hPp
  obtain ⟨xx, u, hu, hval⟩ := harmonicValue_translate_dvd_unit E H Dw l Xo c nab hnab T io y C P htors ϖ hϖ F v hv
    n D' A' G' pD pA pG U' PU oD' hx ho α N hN hα hMb θ θα hθ hθα p w ζ x t₀ t (1 * N) rfl (one_mul N).symm σ' h
    hw hfo hq hphi hsm hexp hgerm hkill
  refine ⟨xx, u * algebraMap T.Fr F (io (nrm Dw c a α)), ?_, fun f hf => ?_⟩
  · rw [v.map_mul, hu, zero_add]
    refine val_nonneg_of_isIntegral v (map_isIntegral_int _ (map_isIntegral_int _ ?_))
    exact IsIntegral.prod _ fun τ _ => (map_isIntegral_int _ (Algebra.IsIntegral.isIntegral α)).pow _
  · rw [hval a Pp hPp f hf, map_mul, _root_.mul_assoc]
