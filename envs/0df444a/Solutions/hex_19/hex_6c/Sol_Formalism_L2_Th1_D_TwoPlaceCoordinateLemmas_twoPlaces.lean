-- Prove2me | solution 1 for Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas.twoPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:46:37.454434+00:00
-- url     : https://prove2.me/submissions/63a00a9b-4181-4129-9627-5a8dbc22e848

import Definitions.hex_2d.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TwoPlaces
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Definitions.hex_5f.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionRelationOfExpSpec
import Definitions.hex_b2.hex_ff.Def_Formalism_GaussJetBounds_StatementW
import Definitions.hex_e7.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_TwoPlaces
import Theorems.hex_78.hex_a2.Thm_Formalism_L2_Th1_D_TwoPlaceCoordinateLemmas_cc_xOfZ
import Theorems.hex_9c.hex_3b.Thm_Formalism_L2_Th1_D_TwoPlaceCoordinateLemmas_comp_fam
import Theorems.hex_b4.hex_23.Thm_Formalism_FG_FormalGroupCoefficients_hsX
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_8c.hex_eb.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_cc_serAlong
import Theorems.hex_2a.hex_2e.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_cc_sumE
import Theorems.hex_1f.hex_8d.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_hsX
import Theorems.hex_72.hex_c9.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_integral_serAlong
import Theorems.hex_8b.hex_dc.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_serAlong_mvExp
import Theorems.hex_85.hex_24.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_serAlong_neg
import Theorems.hex_c2.hex_d7.Thm_Formalism_L2_Th1_D_BiextensionAlongSeries_subst_serAlong
import Theorems.hex_d0.hex_ab.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_zero
import Theorems.hex_17.hex_f3.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_mvExp_zero__131a26adf023
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog bSum idM ZV serAlong HasJetBound OrbitsMul opAlong jetPairPoly)
open Formalism.InvariantFactorPaths.G7 (Simeq UnrOK IsLawOfLog)
open MvPowerSeries
open Formalism.L2.Th1.D Formalism.L2.Th1.D.BiextensionAlongSeries
namespace Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
theorem _root_.solution (h : RelativeThetaFactorization) : TwoPlaces := by
  intro K0 K _ _ _ _ _ _ l d₁ d₂ N0 N1 _ _ σ j hK hj hd₁ he₁ hd₂ he₂ F hF be0 hF1 hF2 ι₁ ι₂ _ _ _ _
    om₁ oms₁ om₂ oms₂ hO₁ hT₁ hO₂ hT₂ ζ₁ ζ₂ hζ₁ hζ₂ U0 Φ hU0 hΦ0 hΦ
  have hl : 2 ≤ l := hK.1.two_le
  obtain ⟨U₁, hU₁, e₁⟩ := h K0 K l d₁ N0 N1 σ j hK hj hd₁ he₁ F hF be0 hF1 hF2 ι₁ om₁ oms₁ hO₁ hT₁
    ζ₁ hζ₁ (PV ι₂ N0 N1) U0 Φ (sumE (map j be0)) hU0 hΦ0 hΦ
  have hb0 : constantCoeff (map j be0) = 0 := by
    rw [constantCoeff_map]
    have := hF1.1 0 (Or.inl rfl)
    rw [coeff_zero_eq_constantCoeff_apply] at this
    rw [this, map_zero]
  have hS0 : constantCoeff (sumE (ι := ι₂) (N0 := N0) (N1 := N1) (map j be0)) = 0 := cc_sumE hb0
  have hz : serAlong (K := K) (Sum.inr : ZV d₁ N0 N1 → PV ι₂ N0 N1 ⊕ ZV d₁ N0 N1) 0 = 0 := by
    unfold serAlong
    exact TorusDerivation.subst_zero (hsX _)
  obtain ⟨U₂, hU₂, e₂⟩ := h K0 K l d₂ N0 N1 σ j hK hj hd₂ he₂ F hF be0 hF1 hF2 ι₂ om₂ oms₂ hO₂ hT₂
    ζ₂ hζ₂ (ZV d₁ N0 N1) (serAlong Sum.swap U₁) (serAlong Sum.inl (sumE (map j be0))) 0
    (integral_serAlong _ hU₁) (cc_serAlong _ hS0)
    (by rw [hz, add_zero]; exact (Formalism.InvariantFactorPaths.G7.Top.simeqRules K _).1 _)
  refine ⟨serAlong Sum.swap U₂, integral_serAlong _ hU₂, ?_⟩
  intro g₁ g₂ hg₁0 hg₁ hg₂0 hg₂
  have E1 := e₁ g₁ hg₁0 hg₁
  have E2 := e₂ g₂ hg₂0 hg₂
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = xOfZ (d := d₁) (N0 := N0) (N1 := N1) l j σ om₁ oms₁ := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = xOfZ (d := d₂) (N0 := N0) (N1 := N1) l j σ om₂ oms₂ := ⟨_, rfl⟩
  have cx₁ : ∀ x, constantCoeff (x₁ x) = 0 := fun x => by rw [hx₁]; exact cc_xOfZ hl j σ om₁ oms₁ x
  have cx₂ : ∀ x, constantCoeff (x₂ x) = 0 := fun x => by rw [hx₂]; exact cc_xOfZ hl j σ om₂ oms₂ x
  obtain ⟨Ex₁, hEx₁⟩ : ∃ E, E = mvExp (-(bSum (idM : ZV d₁ N0 N1 → ZV d₁ N0 N1 → K)
      (map j (beMean l σ be0 om₁ oms₁ ζ₁)))) := ⟨_, rfl⟩
  obtain ⟨Ex₂, hEx₂⟩ : ∃ E, E = mvExp (-(bSum (idM : ZV d₂ N0 N1 → ZV d₂ N0 N1 → K)
      (map j (beMean l σ be0 om₂ oms₂ ζ₂)))) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S, S = sumE (ι := ι₂) (N0 := N0) (N1 := N1) (map j be0) := ⟨_, rfl⟩
  rw [← hx₁, ← hEx₁, ← hS₂] at E1
  rw [← hx₂, ← hEx₂, ← hS₂] at E2
  rw [← hx₁, ← hx₂, ← hEx₁, ← hEx₂]
  rw [← hS₂] at hS0

  obtain ⟨Cs, hCs⟩ : ∃ Cs : ZV d₁ N0 N1 ⊕ PV ι₂ N0 N1 → MvPowerSeries (ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) K,
      Cs = Sum.elim (fun y => X (Sum.inl y)) (fun x => serAlong Sum.inr (x₂ x)) := ⟨_, rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ Ds : ZV d₂ N0 N1 ⊕ ZV d₁ N0 N1 → MvPowerSeries (ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) K,
      Ds = Sum.elim (fun y => X (Sum.inr y)) (fun y => serAlong Sum.inl (g₁ y)) := ⟨_, rfl⟩
  have hC : HasSubst Cs := hasSubst_of_constantCoeff_zero fun x => by
    rw [hCs]; rcases x with x | x
    · simp
    · exact cc_serAlong _ (cx₂ x)
  have hD : HasSubst Ds := hasSubst_of_constantCoeff_zero fun x => by
    rw [hDs]; rcases x with x | x
    · simp
    · exact cc_serAlong _ (hg₁0 x)
  have hCl : ∀ f : MvPowerSeries (ZV d₁ N0 N1) K, subst Cs (serAlong Sum.inl f) = serAlong Sum.inl f :=
    fun f => by rw [subst_serAlong _ hC, hCs]; rfl
  have hCr : ∀ f : MvPowerSeries (PV ι₂ N0 N1) K, subst Cs (serAlong Sum.inr f) =
      subst (fun x => serAlong Sum.inr (x₂ x)) f :=
    fun f => by rw [subst_serAlong _ hC, hCs]; rfl
  have hDl : ∀ f : MvPowerSeries (ZV d₂ N0 N1) K, subst Ds (serAlong Sum.inl f) = serAlong Sum.inr f :=
    fun f => by rw [subst_serAlong _ hD, hDs]; rfl
  have hDr : ∀ f : MvPowerSeries (ZV d₁ N0 N1) K, subst Ds (serAlong Sum.inr f) =
      subst (fun y => serAlong Sum.inl (g₁ y)) f :=
    fun f => by rw [subst_serAlong _ hD, hDs]; rfl
  have hsA : ∀ {α β γ : Type} [Finite α] [Finite β] (u : α → MvPowerSeries γ K)
      (v : β → MvPowerSeries γ K), (∀ x, constantCoeff (u x) = 0) → (∀ x, constantCoeff (v x) = 0) →
      HasSubst (Sum.elim u v) := fun u v hu hv =>
    hasSubst_of_constantCoeff_zero fun x => by rcases x with x | x <;> simp [hu, hv]

  obtain ⟨G, hG⟩ : ∃ G : ZV d₁ N0 N1 ⊕ PV ι₂ N0 N1 → MvPowerSeries (ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) K,
      G = Sum.elim (fun y => serAlong Sum.inl (g₁ y)) (fun x => serAlong Sum.inr (x₂ x)) := ⟨_, rfl⟩
  have F1' := congrArg (subst Cs) E1
  rw [subst_mul hC, subst_mul hC, hCl, hCr,
    comp_fam (hsA _ _ (fun x => cc_serAlong _ (cx₁ x)) (fun y => constantCoeff_X _)) hC _
      (Sum.elim (fun x => serAlong Sum.inl (x₁ x)) (fun x => serAlong Sum.inr (x₂ x)))
      (by
        intro x; rcases x with x | x
        · exact hCl _
        · simp only [Sum.elim_inr]; rw [subst_X hC, hCs]; rfl),
    comp_fam (hsA _ _ (fun x => cc_serAlong _ (hg₁0 x)) (fun y => constantCoeff_X _)) hC _ G
      (by
        intro x; rw [hG]; rcases x with x | x
        · exact hCl _
        · simp only [Sum.elim_inr]; rw [subst_X hC, hCs]; rfl)] at F1'
  have F2' := congrArg (subst Ds) E2
  have hone : serAlong (K := K) (Sum.inr : ZV d₁ N0 N1 → ZV d₂ N0 N1 ⊕ ZV d₁ N0 N1)
      (mvExp (-0)) = 1 := by
    rw [neg_zero, Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.mvExp_zero']
    unfold serAlong
    rw [← coe_substAlgHom (hsX _), map_one]
  rw [hone, mul_one, subst_mul hD, hDl,
    comp_fam (hsA _ _ (fun x => cc_serAlong _ (cx₂ x)) (fun y => constantCoeff_X _)) hD _
      (Sum.elim (fun x => serAlong Sum.inr (x₂ x)) (fun y => serAlong Sum.inl (g₁ y)))
      (by
        intro x; rcases x with x | x
        · exact hDl _
        · simp only [Sum.elim_inr]; rw [subst_X hD, hDs]; rfl),
    comp_fam (hsA _ _ (fun x => cc_serAlong _ (hg₂0 x)) (fun y => constantCoeff_X _)) hD _
      (Sum.elim (fun x => serAlong Sum.inr (g₂ x)) (fun y => serAlong Sum.inl (g₁ y)))
      (by
        intro x; rcases x with x | x
        · exact hDl _
        · simp only [Sum.elim_inr]; rw [subst_X hD, hDs]; rfl)] at F2'
  have hH : HasSubst (Sum.elim (fun x => serAlong (K := K) (Sum.inr : _ → ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) (x₂ x))
      (fun y => serAlong Sum.inl (g₁ y))) :=
    hsA _ _ (fun x => cc_serAlong _ (cx₂ x)) (fun y => cc_serAlong _ (hg₁0 y))
  have hT : HasSubst (Sum.elim (fun x => serAlong (K := K) (Sum.inl : _ → ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) (g₁ x))
      (fun y => serAlong Sum.inr (g₂ y))) :=
    hsA _ _ (fun x => cc_serAlong _ (hg₁0 x)) (fun y => cc_serAlong _ (hg₂0 y))
  rw [subst_mul hH, ← serAlong_neg, ← serAlong_mvExp _ (by rw [map_neg, hS0, neg_zero]),
    subst_serAlong _ hH, subst_serAlong _ hH] at F2'
  have k1 : (fun i : ZV d₁ N0 N1 ⊕ PV ι₂ N0 N1 =>
      Sum.elim (fun x => serAlong (K := K) (Sum.inr : _ → ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) (x₂ x))
      (fun y => serAlong Sum.inl (g₁ y)) (Sum.swap i)) = G := by
    rw [hG]; funext i; rcases i with i | i <;> rfl
  have k2 : (fun i : ZV d₂ N0 N1 ⊕ ZV d₁ N0 N1 =>
      Sum.elim (fun x => serAlong (K := K) (Sum.inl : _ → ZV d₁ N0 N1 ⊕ ZV d₂ N0 N1) (g₁ x))
      (fun y => serAlong Sum.inr (g₂ y)) (Sum.swap i)) =
      Sum.elim (fun x => serAlong Sum.inr (g₂ x)) (fun y => serAlong Sum.inl (g₁ y)) := by
    funext i; rcases i with i | i <;> rfl
  rw [k1] at F2'
  simp only [Sum.elim_inl] at F2'
  rw [F1', subst_serAlong _ hT, k2, ← mul_assoc, mul_right_comm _ (serAlong Sum.inl Ex₁), mul_comm (subst G U₁), F2']
  ring
end Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
