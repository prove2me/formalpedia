-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_omega21
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:55:34.086258+00:00
-- url     : https://prove2.me/submissions/012a146f-7822-4fb3-8e45-01038f3a1769

import Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma secPullback_RSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (RSec genericH_isHomogeneous P4_test_isHomogeneous k hU) =
      secRes sU1xTK hk (RRect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.secPullback_RSec k hU hWU hk
private lemma secPullback_GInvSec_mul_GRect (i : Fin 5) (k : Fin 4)
    {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (GInvSec genericH_isHomogeneous i k hU) *
        secRes sU1xTK hk (GRect k i) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.secPullback_GInvSec_mul_GRect i k hU hWU hk
private lemma deRhamMap_secPullback_PhiForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 3
        (FptCechOmegaLift.PhiForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i)).1 =
      phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.deRhamMap_secPullback_PhiForm k hU hWU hk i
private lemma deRhamMap_secPullback_ThetaForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous;
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i j : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 2
        (FptCechOmegaLift.ThetaForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i j)).1 =
      thetaFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.deRhamMap_secPullback_ThetaForm k hU hWU hk i j
private lemma open80_inf_rectOpen_eq_basicOpen (rb : Fin 5 × Fin 16) (k0 : Fin 4) :
    open80 rb ⊓ rectOpen k0 = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
      (coordRect k0 (idxK rb.2) * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_pullback.open80_inf_rectOpen_eq_basicOpen rb k0

private lemma secPullback_secRes_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U V : Y.Opens} (hUV : V ≤ U) {W : X.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (x : Sec sY U) :
    secPullback hf hWV (secRes sY hUV x) =
      secPullback hf (hWV.trans (Scheme.Hom.preimage_mono f hUV)) x := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ f.appLE V W hWV).hom x =
    (f.appLE U W (hWV.trans (Scheme.Hom.preimage_mono f hUV))).hom x
  rw [Scheme.Hom.map_appLE]

private lemma secRes_secPullback_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {W V : X.Opens} (hWU : W ≤ f ⁻¹ᵁ U) (hVW : V ≤ W) (x : Sec sY U) :
    secRes sX hVW (secPullback hf hWU x) = secPullback hf (hVW.trans hWU) x := by
  change (f.appLE U W hWU ≫ X.presheaf.map (homOfLE hVW).op).hom x =
    (f.appLE U V (hVW.trans hWU)).hom x
  rw [Scheme.Hom.appLE_map]

lemma tkOpen4_eq_basicOpen_Z (k : Fin 4) :
    (tkOpen4 k : (THScheme genericH_isHomogeneous).Opens) =
      letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc) := by
  fin_cases k <;> rfl

private lemma cov80_inter_le_preimage_cov16 {q : ℕ} (β : Fin (q + 1) → Fin 80) :
    opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ opensInter cov16_TK.open_ (ρ80_16 ∘ β) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  rw [mem_opensInter] at hx
  intro m
  exact hρ80_16 (β m) (hx m)

/-- Explicit evaluation of `deRhamSecRes` of `omega80 2 1` in chart `k0`. -/
lemma omega80_21_res_val {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 2 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β) :
    let a0 := idxI (e80.symm (β 0)).2
    let a1 := idxI (e80.symm (β 1)).2
    let u0 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 0).trans (open80_le_preimage_cov16 _)))
    let u1 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 1).trans (open80_le_preimage_cov16 _)))
    (deRhamSecRes sU1xTK hWβ 2 (omega80 2 1 ⟨rfl⟩ β)).1 =
      (-(secRes sU1xTK hk0 (RRect k0) * u0.unit⁻¹.1 * u1.unit⁻¹.1)) •
        thetaFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s))) a0 a1 := by
  intro a0 a1 u0 u1
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let U0 : (THScheme genericH_isHomogeneous).Opens := opensInter cov16_TK.open_ (ρ80_16 ∘ β)
  let U : (THScheme genericH_isHomogeneous).Opens := U0 ⊓ tkOpen4 k0
  have hU_le_U0 : U ≤ U0 := inf_le_left
  have hU_k0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (Z_hom FptSymbols.genericH k0.castSucc) := by
    rw [← tkOpen4_eq_basicOpen_Z k0]; exact inf_le_right
  have hβ_U0 : opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ U0 := cov80_inter_le_preimage_cov16 β
  have hW_U : W ≤ π₂TH ⁻¹ᵁ U := by
    change W ≤ π₂TH ⁻¹ᵁ (U0 ⊓ tkOpen4 k0)
    rw [Scheme.Hom.preimage_inf]
    refine le_inf (hWβ.trans hβ_U0) ?_
    change W ≤ π₂TH ⁻¹ᵁ tkOpen4 k0
    rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]; exact hk0
  have hU_0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH k0.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous a0 k0 (idxK (e80.symm (β 0)).2)
      (hU_le_U0.trans (opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0)) hU_k0
  have hU_1 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH a1 * Z_hom FptSymbols.genericH k0.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous a1 k0 (idxK (e80.symm (β 1)).2)
      (hU_le_U0.trans (opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 1)) hU_k0
  let om0 : deRhamSec (sTH genericH_isHomogeneous) U0 2 :=
    omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      2 1 ⟨rfl⟩ (ρ80_16 ∘ β)
  have hpb_orig : omega80 2 1 ⟨rfl⟩ β = deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 2 om0 := rfl
  rw [hpb_orig]
  have hcomm : (secRes sU1xTK hWβ).comp (secPullback π₂TH_comp_sTH hβ_U0) =
      (secPullback π₂TH_comp_sTH hW_U).comp (secRes (sTH genericH_isHomogeneous) hU_le_U0) := by
    ext x
    exact (secRes_secPullback_cup π₂TH_comp_sTH hβ_U0 hWβ x).trans
      (secPullback_secRes_cup π₂TH_comp_sTH hU_le_U0 hW_U x).symm
  have h1 := LinearMap.congr_fun (deRhamMap_comp (secRes sU1xTK hWβ)
    (secPullback π₂TH_comp_sTH hβ_U0) 2) om0
  have h2 := LinearMap.congr_fun (deRhamMap_comp (secPullback π₂TH_comp_sTH hW_U)
    (secRes (sTH genericH_isHomogeneous) hU_le_U0) 2) om0
  change (((deRhamMap (secRes sU1xTK hWβ) 2).comp (deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 2)) om0).1 = _
  rw [← h1, hcomm, h2, LinearMap.comp_apply]
  have hres_om : deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 2 om0 =
      omegaSec genericH_isHomogeneous P4_test_isHomogeneous a0 a1 k0 hU_0 hU_1 := by
    have h0 : U0 ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH (idxK (e80.symm (β 0)).2).castSucc) :=
      opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0
    have h1' : U0 ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH a1 * Z_hom FptSymbols.genericH (idxK (e80.symm (β 1)).2).castSucc) :=
      opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 1
    have h1k := le_basicOpen_gk_of_le genericH_isHomogeneous a1 (idxK (e80.symm (β 0)).2)
      (idxK (e80.symm (β 1)).2) h1' (h0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 _))
    change deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 2
      (omegaSec genericH_isHomogeneous P4_test_isHomogeneous a0 a1 (idxK (e80.symm (β 0)).2) h0 h1k) = _
    rw [omegaSec_res]
    exact omegaSec_chart_change genericH_isHomogeneous P4_test_isHomogeneous a0 a1
      k0 (idxK (e80.symm (β 0)).2) hU_0 hU_1 (hU_le_U0.trans h0) (hU_le_U0.trans h1k)
  change (deRhamMap (secPullback π₂TH_comp_sTH hW_U) 2
      (deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 2 om0)).1 = _
  rw [hres_om, omegaSec_eq_with_hUZ genericH_isHomogeneous P4_test_isHomogeneous a0 a1 k0 hU_0 hU_1 hU_k0,
    deRhamMap_smul, SetLike.val_smul, deRhamMap_secPullback_ThetaForm k0 hU_k0 hW_U hk0 a0 a1]
  congr 1
  rw [map_neg, map_mul, map_mul, secPullback_RSec k0 hU_k0 hW_U hk0]
  have hu0_eq : secPullback π₂TH_comp_sTH hW_U (GInvSec genericH_isHomogeneous a0 k0 hU_0) = u0.unit⁻¹.1 :=
    u0.mul_right_cancel ((secPullback_GInvSec_mul_GRect a0 k0 hU_0 hW_U hk0).trans u0.val_inv_mul.symm)
  have hu1_eq : secPullback π₂TH_comp_sTH hW_U (GInvSec genericH_isHomogeneous a1 k0 hU_1) = u1.unit⁻¹.1 :=
    u1.mul_right_cancel ((secPullback_GInvSec_mul_GRect a1 k0 hU_1 hW_U hk0).trans u1.val_inv_mul.symm)
  rw [hu0_eq, hu1_eq]

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupCov80Omega21Bundle where
  omega80_21_res_val := FptGysinBindCup.omega80_21_res_val
