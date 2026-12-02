-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.bd_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:45.261333+00:00
-- url     : https://prove2.me/submissions/8477ea2b-bed1-4af4-9118-a8665a6da387

import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul

set_option autoImplicit false
open scoped BigOperators ContDiff
open GlobalTheory.SW.KernSum
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)

private theorem scoutKernelAdd {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {σ : Type} (P Q : MvPolynomial σ ℂ) (u : σ → W) {F G : W × W → ℂ}
    (hF : ∀ p, AnalyticAt ℂ F p) (hG : ∀ p, AnalyticAt ℂ G p) :
    bd P Q u (fun p => F p + G p) = bd P Q u F + bd P Q u G := by
  classical
  have hpart (H : W × W → ℂ) (hH : ContDiff ℂ ∞ H) (n : ℕ) :
      ContDiff ℂ ∞ (fun p : W × W =>
        iteratedFDeriv ℂ n (fun w => H (p.1, w)) p.2) := by
    induction n with
    | zero =>
        exact hH.continuousLinearMap_comp
          ((continuousMultilinearCurryFin0 ℂ W ℂ).symm :
            ℂ →L[ℂ] W [×0]→L[ℂ] ℂ)
    | succ n ih =>
        have hc : ContDiff ℂ ∞
            (Function.uncurry (fun p : W × W => fun w : W =>
              iteratedFDeriv ℂ n (fun y => H (p.1, y)) w)) :=
          ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
        have hd : ContDiff ℂ ∞ (fun p : W × W =>
            fderiv ℂ (fun w : W => iteratedFDeriv ℂ n
              (fun y => H (p.1, y)) w) p.2) :=
          hc.fderiv contDiff_snd (by simp)
        exact hd.continuousLinearMap_comp
          ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) => W) ℂ).symm :
            (W →L[ℂ] W [×n]→L[ℂ] ℂ) →L[ℂ] W [×(n + 1)]→L[ℂ] ℂ)
  have hsmooth (R : MvPolynomial σ ℂ) (H : W × W → ℂ)
      (hH : ContDiff ℂ ∞ H) :
      ContDiff ℂ ∞ (fun z => polyDeriv R u (fun w => H (z, w)) 0) := by
    unfold polyDeriv
    apply ContDiff.sum
    intro m hm
    apply contDiff_const.mul
    exact ((hpart H hH _).comp (contDiff_id.prodMk contDiff_const)).continuousLinearMap_comp
      (ContinuousMultilinearMap.apply ℂ
        (fun _ : Fin (Multiset.card (Finsupp.toMultiset m)) => W) ℂ
        (fun k => u ((Finsupp.toMultiset m).toList.get
          (k.cast (Multiset.length_toList _).symm))))
  have hadd (R : MvPolynomial σ ℂ) (A B : W → ℂ)
      (hA : ContDiff ℂ ∞ A) (hB : ContDiff ℂ ∞ B) (x : W) :
      polyDeriv R u (fun w => A w + B w) x =
        polyDeriv R u A x + polyDeriv R u B x := by
    change polyDeriv R u (A + B) x = _
    simp only [polyDeriv]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hAn : ContDiffAt ℂ (Multiset.card (Finsupp.toMultiset m)) A x :=
      hA.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
    have hBn : ContDiffAt ℂ (Multiset.card (Finsupp.toMultiset m)) B x :=
      hB.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
    rw [iteratedFDeriv_add_apply hAn hBn]
    simp only [ContinuousMultilinearMap.add_apply, mul_add]
  have hFc : ContDiff ℂ ∞ F :=
    contDiff_iff_contDiffAt.mpr (fun p => (hF p).contDiffAt)
  have hGc : ContDiff ℂ ∞ G :=
    contDiff_iff_contDiffAt.mpr (fun p => (hG p).contDiffAt)
  have hinner (z : W) :
      polyDeriv Q u (fun w => F (z, w) + G (z, w)) 0 =
        polyDeriv Q u (fun w => F (z, w)) 0 +
          polyDeriv Q u (fun w => G (z, w)) 0 :=
    hadd Q _ _ (hFc.comp (contDiff_const.prodMk contDiff_id))
      (hGc.comp (contDiff_const.prodMk contDiff_id)) 0
  unfold bd
  simp_rw [hinner]
  exact hadd P _ _ (hsmooth Q F hFc) (hsmooth Q G hGc) 0


theorem solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {σ : Type} (P Q : MvPolynomial σ ℂ) (u : σ → W) {κ : Type} (s : Finset κ)
    {F : κ → W × W → ℂ} (hF : ∀ k p, AnalyticAt ℂ (F k) p) :
    bd P Q u (fun p => ∑ k ∈ s, F k p) = ∑ k ∈ s, bd P Q u (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [bd, polyDeriv]
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [scoutKernelAdd P Q u (hF k)
        (fun p => s.analyticAt_fun_sum (fun j hj => hF j p))]
      rw [ih]
