-- Prove2me | Definitions.hex_91.hex_74.Def_MTightCornerChenGroupFinal
-- name    : MTightCornerChenGroupFinal
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:31:56.563584+00:00
-- url     : https://prove2.me/theorems/9174b031-4719-57bc-af16-c11275ab6fb5
-- title:
--   Matroid prophet module Submission.TightCorner.ChenGroupFinal
-- statement:
--   Module `Submission.TightCorner.ChenGroupFinal` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenGroupFinal.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_44.hex_f7.Def_MTightCornerChenGroupRank
import Definitions.hex_27.hex_db.Def_MTightCornerZenGroup
import Definitions.hex_54.hex_63.Def_MOAIProbabilityMatroidProphetAlgorithmWeightedPayoff
/- Copyright (c) 2026 Max Petersen (@mvp593) and Mathing Lab 56 contributors. Apache-2.0; see LICENSE and NOTICE. Adapted for mixed-exit transfer. -/

namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm

noncomputable def chenMainAverage {n : ℕ} (H : Finset (Fin n))
    (f : MainMasks n → ℝ) : ℝ :=
  bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
    bitsExpectation (fun _ => (tau : ℝ)) univ (fun C =>
      bitsExpectation (fun _ => (tau : ℝ)) univ (fun T =>
        fairParityExpectation (fun p => f ⟨H,D,C \ D,T \ D,p⟩))))

theorem chenMainAverage_mono {n : ℕ} (H : Finset (Fin n)) {f g : MainMasks n → ℝ}
    (hf : ∀ m, m.H = H → f m ≤ g m) : chenMainAverage H f ≤ chenMainAverage H g := by
  unfold chenMainAverage
  have hr₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hr₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have ht₀ : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have ht₁ : (tau : ℝ) ≤ 1 := by norm_num [tau]
  apply bitsExpectation_mono _ (fun _ => hr₀) (fun _ => hr₁)
  intro D _
  apply bitsExpectation_mono _ (fun _ => ht₀) (fun _ => ht₁)
  intro C _
  apply bitsExpectation_mono _ (fun _ => ht₀) (fun _ => ht₁)
  intro T _
  exact div_le_div_of_nonneg_right (add_le_add (hf _ rfl) (hf _ rfl)) (by norm_num)

private theorem group_join (y u high z final : ℝ)
    (hz : (gamma : ℝ) * y - ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 4) * u - (a0 : ℝ) ≤ 9/32 * z)
    (hr : (tau : ℝ) / 4 * z ≤ final + ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ)) * high) :
    (boost : ℝ) / (K : ℝ) * ((gamma : ℝ) * y -
      ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 4) * u -
      ((K : ℝ) / (boost : ℝ) * ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ))) * high - (a0 : ℝ)) ≤ final := by
  have hk : (K : ℝ) ≠ 0 := by norm_num [K,kappa,nu]
  have hb : (boost : ℝ) ≠ 0 := by norm_num [boost]
  have he : (boost : ℝ) / K * (9/32) = (tau : ℝ) / 4 := by norm_num [boost,K,kappa,nu,tau]
  rw [← he] at hr
  have hp : 0 ≤ (boost : ℝ) / K := by norm_num [boost,K,kappa,nu]
  have hid : (boost : ℝ) / K * ((K : ℝ) / boost) = 1 := by
    rw [div_mul_div_cancel₀ hk, div_self hb]
  linear_combination (boost : ℝ) / K * hz + hr -
    ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ)) * high * hid

/-- The conditional final-rank estimate, including all unlisted outcomes. -/
theorem chen_group_final_mean {n : ℕ} (hn : Nonempty (Fin n))
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (H : Fin n → Fin 8 → Bool)
    (w : Fin n → Option ℤ) (i : ℤ) (Y : Finset (Fin n))
    (hY : Y ⊆ trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i) (hI : ∀ x ∈ Y,
      x ∉ Flood.pool M hE kappa (trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i)) :
    let d₀ : MainMasks n := ⟨observedMask H, ∅, ∅, ∅, false⟩
    let U := trueGroup M d₀ w i
    let high := higherTrueGroups M d₀ w i
    (boost : ℝ) / (K : ℝ) * ((gamma : ℝ) * (Y.card : ℝ) -
      ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 4) * (U.card : ℝ) -
      ((K : ℝ) / (boost : ℝ) * ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ))) * (high.card : ℝ) - (a0 : ℝ)) ≤
      chenMainAverage (observedMask H) (fun m => (trueLambda M hE m w i : ℝ)) := by
  intro d₀ U high
  let qD := fun _ : Fin n => (rho : ℝ)
  let qT := fun _ : Fin n => (tau : ℝ)
  let ED := bitsExpectation qD univ
  let ET := bitsExpectation qT univ
  let Z := fun D C : Finset (Fin n) => (proxyMiss M hE ⟨observedMask H,D,C \ D,∅,false⟩ w i Y)
  let R := fun m => (trueLambda M hE m w i : ℝ)
  let c := fun (D C : Finset (Fin n)) => (boost : ℝ)/4 * (((C \ D) ∩ high).card : ℝ) + ((boost : ℝ)+1/20)*((D ∩ high).card : ℝ) / kappa
  have hρ₀ : 0 ≤ (rho : ℝ) := by norm_num [rho]
  have hρ₁ : (rho : ℝ) ≤ 1 := by norm_num [rho]
  have hPC (D : Finset (Fin n)) : (tau : ℝ) / 4 * ET (Z D) ≤
      ET (fun C => ET (fun T => fairParityExpectation (fun p => R ⟨observedMask H,D,C \ D,T \ D,p⟩))) + ET (c D) :=
    group_transfer M hE ⟨observedMask H,D,∅,∅,false⟩ w i Y hY
  have h26 := bitsExpectation_mono qD (fun _ => hρ₀) (fun _ => hρ₁) univ (fun D _ => hPC D)
  rw [bitsExpectation_mul_left,bitsExpectation_add] at h26
  have hc : ED (fun D => ET (c D)) = ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / kappa) * high.card := by
    dsimp only [ED, ET, c]
    simp only [bitsExpectation_add, bitsExpectation_mul_left, div_eq_mul_inv, bitsExpectation_mul_right, bitsExpectation_const,
      qD, qT, guard_inter_mean, mask_inter_mean]
    ring
  unfold ED at hc
  rw [hc] at h26
  exact group_join _ _ _ _ _ (chen_group_nominal_mean hn M hE H w i Y hY hI) h26

end TightCorner.ChenPolicy


