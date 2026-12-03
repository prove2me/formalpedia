-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveH0
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:45:57.148509+00:00
-- url     : https://prove2.me/submissions/2e923ea7-a4fd-43b8-9d94-528bcde01f5e

import Definitions.hex_00.hex_9a.Def_HodgeComputerFPT_PurityGlobal_CurveCech
import Theorems.hex_26.hex_6e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_curveDvr

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

private lemma isIntegral_K_of_derL_eq_zero {x : LGamma} (hx : derL x = 0) :
    IsIntegral K x :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveDvr).isIntegral_K_of_derL_eq_zero hx

private lemma kaehler_D_eq_zero_of_isIntegral_K {A : Type} [CommRing A] [IsDomain A]
    [Algebra K A] {x : A} (hx : IsIntegral K x) :
    KaehlerDifferential.D K A x = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveDvr).kaehler_D_eq_zero_of_isIntegral_K hx

private lemma curveC_H0_b0_zero (d : (cechDeRhamBicomplex sC covC2).totObj 0)
    (hd_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 d = 0)
    (a₀ : O0Ring) (b₀ : OInfRing)
    (ha₀_eq : d 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 a₀))
    (hb₀_eq : d 0 0 ⟨rfl⟩ ![1] = deRham0Equiv _ (eCov1 b₀))
    (ha₀_zero : a₀ = 0) : b₀ = 0 := by
  have h01_fn := congrFun (congrFun (congrFun hd_cyc 0) (0 + 1)) ⟨rfl⟩
  rw [KBicomplex.totD_zero_succ (cechDeRhamBicomplex sC covC2) 0 0 ⟨rfl⟩ d] at h01_fn
  have h01 := congrFun h01_fn ![0, 1]
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 1] k) 0 (d 0 0 ⟨rfl⟩ (![0, 1] ∘ k.succAbove)) = 0 at h01
  rw [Fin.sum_univ_two] at h01
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  have hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
    rw [← hf0]; exact opensInter_le_face covC2.open_ ![0, 1] 0
  have hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
    rw [← hf1]; exact opensInter_le_face covC2.open_ ![0, 1] 1
  rw [deRhamSecRes_face_congr hf0 hle0 (d 0 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (d 0 0 ⟨rfl⟩)] at h01
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul,
    ← sub_eq_add_neg] at h01
  have ha0 : d 0 0 ⟨rfl⟩ ![0] = 0 := by rw [ha₀_eq, ha₀_zero, map_zero, map_zero]
  have h01' : deRhamMap (secRes sC hle0) 0 (deRham0Equiv _ (eCov1 b₀)) = 0 := by
    rw [hb₀_eq, ha0, map_zero, sub_zero] at h01
    exact h01
  have h01'' : deRham0Equiv _ (secRes sC hle0 (eCov1 b₀)) = 0 :=
    (deRhamMap_deRham0Equiv (secRes sC hle0) (eCov1 b₀)).symm.trans h01'
  have hsec0 : secRes sC hle0 (eCov1 b₀) = 0 :=
    (deRham0Equiv _).injective (h01''.trans (map_zero _).symm)
  have hO0T : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT b₀) = 0 :=
    eCov01.injective (((secRes_eCov1_to_01 hle0 b₀).symm.trans hsec0).trans (map_zero _).symm)
  have hInfT : algebraMap OInfRing OInfAwayT b₀ = 0 :=
    overlapAlgEquiv.symm.injective (hO0T.trans (map_zero _).symm)
  have hL : algebraMap OInfRing LGammaInf b₀ = 0 := by
    have := congrArg oInfAwayTToLGammaInf hInfT
    rw [oInfAwayTToLGammaInf_alg, map_zero] at this
    exact this
  exact IsFractionRing.injective OInfRing LGammaInf (hL.trans (map_zero _).symm)

private lemma mkCurve0Cochain_d_eq_zero (g₀ : O0Ring) (gInf : OInfRing)
    (hDg₀ : KaehlerDifferential.D K O0Ring g₀ = 0)
    (hDgInf : KaehlerDifferential.D K OInfRing gInf = 0)
    (hagree : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) =
      algebraMap O0Ring O0AwayT g₀) :
    (cechDeRhamComplex sC covC2).d 0 (mkCurve0Cochain g₀ gInf) = 0 := by
  change KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) = 0
  funext p q hpq
  match p, q, hpq with
  | 1, 0, _ =>
    funext α
    have hα : α = ![0] ∨ α = ![1] := by
      rcases fin_two_cases (α 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    rcases hα with rfl | rfl
    · rw [mkCurve0Cochain_totD_10_0, hDg₀, map_zero, map_zero]; rfl
    · rw [mkCurve0Cochain_totD_10_1, hDgInf, map_zero, map_zero]; rfl
  | 0, 1, _ =>
    funext α
    have hcase : α = ![0, 0] ∨ α = ![1, 1] ∨ α = ![0, 1] ∨ α = ![1, 0] := by
      rcases fin_two_cases (α 0) with h0 | h1 <;>
        rcases fin_two_cases (α 1) with k0 | k1
      · left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
    rcases hcase with rfl | rfl | rfl | rfl
    · exact mkCurve0Cochain_totD_01_00 g₀ gInf
    · exact mkCurve0Cochain_totD_01_11 g₀ gInf
    · rw [mkCurve0Cochain_totD_01_01, hagree, sub_self, map_zero, map_zero]; rfl
    · rw [mkCurve0Cochain_totD_01_10, hagree, sub_self, map_zero, map_zero, map_zero]; rfl
  | _ + 2, _, h => exact absurd h.down (by omega)
  | 1, _ + 1, h => exact absurd h.down (by omega)
  | 0, _ + 2, h => exact absurd h.down (by omega)
  | 0, 0, h => exact absurd h.down (by omega)

private lemma curveC_H0_restrict_injective :
    Function.Injective
      ((pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).mapH 0) := by
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  intro x₁ x₂ hxeq
  induction x₁ using Submodule.Quotient.induction_on with | H c₁ =>
  induction x₂ using Submodule.Quotient.induction_on with | H c₂ =>
  rw [Submodule.Quotient.eq]
  have hdiff : φ.mapH 0 ((cechDeRhamComplex sC covC2).mkH 0 (c₁.1 - c₂.1)
      (by rw [map_sub, LinearMap.mem_ker.mp c₁.2, LinearMap.mem_ker.mp c₂.2, sub_self])) = 0 := by
    change φ.mapH 0 (Submodule.Quotient.mk c₁ - Submodule.Quotient.mk c₂) = 0
    rw [map_sub, sub_eq_zero]; exact hxeq
  rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hdiff
  obtain ⟨y, hy⟩ := hdiff
  have hφ0 : φ.f 0 (c₁.1 - c₂.1) = 0 := by rw [← hy]; rfl
  set d := c₁.1 - c₂.1
  have hd_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 d = 0 := by
    change (cechDeRhamComplex sC covC2).d 0 d = 0
    rw [map_sub, LinearMap.mem_ker.mp c₁.2, LinearMap.mem_ker.mp c₂.2, sub_self]
  have hd0 : d = 0 := by
    funext p q hpq
    have hp0 : p = 0 := (Nat.add_eq_zero_iff.mp hpq.down).1
    have hq0 : q = 0 := (Nat.add_eq_zero_iff.mp hpq.down).2
    subst hp0; subst hq0
    funext α
    let a₀ : O0Ring := eCov0.symm ((deRham0Equiv _).symm (d 0 0 ⟨rfl⟩ ![0]))
    let b₀ : OInfRing := eCov1.symm ((deRham0Equiv _).symm (d 0 0 ⟨rfl⟩ ![1]))
    have ha₀_eq : d 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 a₀) := by simp [a₀]
    have hb₀_eq : d 0 0 ⟨rfl⟩ ![1] = deRham0Equiv _ (eCov1 b₀) := by simp [b₀]
    have ha₀_zero : a₀ = 0 := by
      have hpt := congrFun (congrFun (congrFun (congrFun hφ0 0) 0) ⟨rfl⟩) ![0]
      dsimp only [φ] at hpt
      rw [pullbackChainMap_U1_at_0_deg0 d] at hpt
      rw [ha₀_eq, deRhamMap_deRham0Equiv, secPullback_eCov0] at hpt
      have hR1 : algebraMap O0Ring R1 a₀ = 0 :=
        eCovU1.injective (((deRham0Equiv _).injective (hpt.trans (map_zero _).symm)).trans (map_zero _).symm)
      exact o0_algebraMap_injective (by rw [← r1ToLGamma_algebraMap, hR1, map_zero, map_zero])
    have hb₀_zero : b₀ = 0 := curveC_H0_b0_zero d hd_cyc a₀ b₀ ha₀_eq hb₀_eq ha₀_zero
    have hα : α = ![0] ∨ α = ![1] := by
      rcases fin_two_cases (α 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    rcases hα with rfl | rfl
    · rw [ha₀_eq, ha₀_zero, map_zero, map_zero]; rfl
    · rw [hb₀_eq, hb₀_zero, map_zero, map_zero]; rfl
  change d ∈ (cechDeRhamComplex sC covC2).boundaries 0
  rw [hd0]; exact Submodule.zero_mem _

private lemma curveC_H0_restrict_surjective :
    Function.Surjective
      ((pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1).mapH 0) := by
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  intro y
  induction y using Submodule.Quotient.induction_on with | H cy =>
  let g : R1 := eCovU1.symm ((deRham0Equiv _).symm (cy.1 0 0 ⟨rfl⟩ ![0]))
  have hg_eq : cy.1 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCovU1 g) := by simp [g]
  have hDg0 : KaehlerDifferential.D K R1 g = 0 := by
    have hcy_d : KBicomplex.totD (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 cy.1 = 0 :=
      LinearMap.mem_ker.mp cy.2
    have h10_fn := congrFun (congrFun (congrFun hcy_d (0 + 1)) 0) ⟨rfl⟩
    rw [KBicomplex.totD_succ_zero (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 0 ⟨rfl⟩ cy.1] at h10_fn
    have h10 := congrFun h10_fn ![0]
    change deRhamDiff K _ 0 (cy.1 0 0 ⟨rfl⟩ ![0]) = 0 at h10
    rw [hg_eq, deRhamDiff_deRham0Equiv] at h10
    have hD_sec : KaehlerDifferential.D K _ (eCovU1 g) = 0 :=
      (deRham1Equiv _).injective (h10.trans (map_zero _).symm)
    have hback := congrArg (kaehlerMap eCovU1.symm.toAlgHom) hD_sec
    rw [kaehlerMap_D, map_zero] at hback
    change KaehlerDifferential.D K R1 (eCovU1.symm (eCovU1 g)) = 0 at hback
    rwa [AlgEquiv.symm_apply_apply] at hback
  have hder_g : derR1 g = 0 := by
    have h := congrArg derR1.liftKaehlerDifferential hDg0
    rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at h
    exact h
  have hderL_g : derL (r1ToLGamma g) = 0 := by rw [derL_r1ToLGamma, hder_g, map_zero]
  have hg_int : IsIntegral K (r1ToLGamma g) := isIntegral_K_of_derL_eq_zero hderL_g
  let g₀ : O0Ring := ⟨r1ToLGamma g, hg_int.tower_top⟩
  have hg₀_R1 : algebraMap O0Ring R1 g₀ = g :=
    r1ToLGamma_injective (by rw [r1ToLGamma_algebraMap]; rfl)
  have hgInf_int : IsIntegral K (lGammaEquivInf (r1ToLGamma g)) := by
    obtain ⟨P, hPm, hPv⟩ := hg_int
    exact ⟨P, hPm, by
      change Polynomial.aeval (lGammaAlgEquivInf.toAlgHom (r1ToLGamma g)) P = 0
      rw [Polynomial.aeval_algHom_apply lGammaAlgEquivInf.toAlgHom]
      change lGammaAlgEquivInf (Polynomial.eval₂ (algebraMap K LGamma) (r1ToLGamma g) P) = 0
      rw [hPv, map_zero]⟩
  let gInf : OInfRing := ⟨lGammaEquivInf (r1ToLGamma g), hgInf_int.tower_top⟩
  have hDg₀ : KaehlerDifferential.D K O0Ring g₀ = 0 := by
    apply kaehler_D_eq_zero_of_isIntegral_K
    obtain ⟨P, hPm, hPv⟩ := hg_int
    refine ⟨P, hPm, o0_algebraMap_injective ?_⟩
    change algebraMap O0Ring LGamma (Polynomial.aeval g₀ P) = algebraMap O0Ring LGamma 0
    rw [map_zero]
    change (IsScalarTower.toAlgHom K O0Ring LGamma) (Polynomial.aeval g₀ P) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K O0Ring LGamma)]
    exact hPv
  have hDgInf : KaehlerDifferential.D K OInfRing gInf = 0 := by
    apply kaehler_D_eq_zero_of_isIntegral_K
    obtain ⟨P, hPm, hPv⟩ := hgInf_int
    refine ⟨P, hPm, IsFractionRing.injective OInfRing LGammaInf ?_⟩
    change algebraMap OInfRing LGammaInf (Polynomial.aeval gInf P) = algebraMap OInfRing LGammaInf 0
    rw [map_zero]
    change (IsScalarTower.toAlgHom K OInfRing LGammaInf) (Polynomial.aeval gInf P) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K OInfRing LGammaInf)]
    exact hPv
  have hagree : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) =
      algebraMap O0Ring O0AwayT g₀ := by
    apply o0AwayTToLGamma_injective
    apply lGammaEquivInf.injective
    rw [← oInfAwayTToLGammaInf_overlapHom]
    have h1 : overlapHom (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf)) =
        algebraMap OInfRing OInfAwayT gInf := overlapEquiv.apply_symm_apply _
    rw [h1, oInfAwayTToLGammaInf_alg, o0AwayTToLGamma_alg]
    rfl
  let x : (cechDeRhamComplex sC covC2).obj 0 := mkCurve0Cochain g₀ gInf
  have hx_0 : x 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCov0 g₀) := mkCurve0Cochain_zero g₀ gInf
  have hx_cyc : (cechDeRhamComplex sC covC2).d 0 x = 0 :=
    mkCurve0Cochain_d_eq_zero g₀ gInf hDg₀ hDgInf hagree
  refine ⟨(cechDeRhamComplex sC covC2).mkH 0 x hx_cyc, ?_⟩
  rw [KChainMap.mapH_mkH]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk cy
  rw [Submodule.Quotient.eq]
  have heq : φ.f 0 x = cy.1 := by
    funext p q hpq
    have hp0 : p = 0 := (Nat.add_eq_zero_iff.mp hpq.down).1
    have hq0 : q = 0 := (Nat.add_eq_zero_iff.mp hpq.down).2
    subst hp0; subst hq0
    funext α
    have hα : α = ![0] := by funext i; fin_cases i; exact Fin.eq_zero _
    subst hα
    dsimp only [φ]
    rw [pullbackChainMap_U1_at_0_deg0 x]
    rw [hx_0, hg_eq, deRhamMap_deRham0Equiv, secPullback_eCov0, hg₀_R1]
  change φ.f 0 x - cy.1 ∈ (cechDeRhamComplex (curveU1.ι ≫ sC) covU1).boundaries 0
  rw [heq, sub_self]; exact Submodule.zero_mem _

/-- Restriction of `H⁰_{dR}` along `curveU1.ι : U₁ ↪ C` is bijective. -/
theorem curveC_H0_restrict_bijective :
    Function.Bijective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 0) := by
  rw [H_dR_pullback_eq_pullbackChainMap (f := curveU1.ι) (sY := sC) rfl
    ⟨curveU1Cover1⟩ ⟨curveCover2⟩ covU1 covC2 ρU1 hρU1 0]
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  change Function.Bijective (⇑(H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 0).toLinearMap ∘
    ⇑(φ.mapH 0) ∘ ⇑(H_dR_equiv sC ⟨curveCover2⟩ covC2 0).symm.toLinearMap)
  exact (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 0).bijective.comp
    (Function.Bijective.comp ⟨curveC_H0_restrict_injective, curveC_H0_restrict_surjective⟩
      (H_dR_equiv sC ⟨curveCover2⟩ covC2 0).symm.bijective)

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalCurveH0Bundle where
  curveC_H0_restrict_bijective := FptPurityGlobal.curveC_H0_restrict_bijective
