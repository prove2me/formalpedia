-- Prove2me | Definitions.hex_2b.hex_d8.Def_DSubmissionMultiscaleFreeVolume
-- name    : DSubmissionMultiscaleFreeVolume
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:24:43.253475+00:00
-- url     : https://prove2.me/theorems/2bd85543-911e-5789-a7e0-488513e5146e
-- title:
--   D module Submission.Multiscale.FreeVolume
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_15.hex_1a.Def_DSubmissionMultiscaleInputsWeight
import Definitions.hex_89.hex_54.Def_DSubmissionMultiscaleTopLevel
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The free volume and `Inputs.weight_le`

With coset coordinates every endpoint side of the rectangle of `σ` runs on
`2^(ell σ) = Π_{p∈D} 2^(r_p - 1)` local labels: exactly the red sources of the key. So

    FV = Σ_{σ realized} 2^(ell σ) ≤ #{(σ, v) : σ realized, Src σ v}.

For a fixed source `v` a realized key with `Src σ v` is determined by its difference set `D` and
its form indices (the common letters are `v` off `D` and zero on `D`, the flips are the first
admissible ones for `v`). Form bank sizes are `|F_{i,s}| ≤ 2^s · Pn²`, and `Σ_D 2^|D| = 3^L`, so

    FV ≤ W · Pn^(2d) · 3^L ≤ W · Pn^(2d) · 2^β,

which is the hypothesis of `InputsWeight.weight_le_of_freeVol` (with `c₀ = 2`). -/

namespace Multiscale.FreeVolume
open OAI.PowerSaving.Binary Finset Filter
open Multiscale.WidthPlan Multiscale.TopLevel
open Policy (beta L d)
noncomputable section

/-! ## Generic shapes -/

section Generic
variable {S : Shape} (B : S.Banks)

/-- Difference sets with in-range form indices. -/
def formBox : Finset (Σ _ : Finset (Fin S.L), Fin S.d → ℕ) :=
  (univ : Finset (Finset (Fin S.L))).sigma fun D =>
    Fintype.piFinset fun i : Fin S.d => range (B.forms i (D ∩ S.block i).card).length

theorem card_formBox : (formBox B).card =
    ∑ D : Finset (Fin S.L), ∏ i : Fin S.d, (B.forms i (D ∩ S.block i).card).length := by
  rw [formBox, card_sigma]
  refine sum_congr rfl fun D _ => ?_
  rw [Fintype.card_piFinset]
  simp only [card_range]

theorem key_ext {σ τ : S.Key} (h1 : σ.D = τ.D) (h2 : σ.form = τ.form)
    (h3 : σ.flip = τ.flip) (h4 : σ.common = τ.common) : σ = τ := by
  cases σ; cases τ; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

open Classical in
/-- The source coset of a realized key has `2^ell` labels, all of them sources. -/
theorem two_pow_ell_le (σ : S.Key) (hσ : σ ∈ S.keyList B) :
    2 ^ S.ell σ ≤ (univ.filter fun v => B.Src σ v).card := by
  classical
  have hc : (univ : Finset (RectangleAction.Local (S.ell σ))).card = 2 ^ S.ell σ := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← hc]
  exact card_le_card_of_injOn (S.srcLabel B σ)
    (fun x _ => mem_filter.mpr ⟨mem_univ _, S.srcLabel_src B σ hσ x⟩)
    (fun x _ y _ h => S.cosetLabel_injective B σ 0 h)

open Classical in
/-- Realized keys with a given source inject into the form box. -/
theorem src_keys_le (v : S.Label) :
    ((S.keyList B).toFinset.filter fun σ => B.Src σ v).card ≤ (formBox B).card := by
  classical
  apply card_le_card_of_injOn (fun σ => (⟨σ.D, σ.form⟩ : Σ _ : Finset (Fin S.L), Fin S.d → ℕ))
  · intro σ hσ
    obtain ⟨hσK, -⟩ := mem_filter.mp hσ
    obtain ⟨v₀, w₀, -, hk, -⟩ := Shape.keyList_spec B σ (List.mem_toFinset.mp hσK)
    simp only [formBox, coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    exact mem_range.mpr (Shape.lt_of_findIdx? (hk.2 i))
  · intro σ₁ h₁ σ₂ h₂ h
    obtain ⟨h₁K, hs₁⟩ := mem_filter.mp h₁
    obtain ⟨h₂K, hs₂⟩ := mem_filter.mp h₂
    have hv₁ := Shape.keyList_valid B σ₁ (List.mem_toFinset.mp h₁K)
    have hv₂ := Shape.keyList_valid B σ₂ (List.mem_toFinset.mp h₂K)
    obtain ⟨hD, hF⟩ := Sigma.mk.inj_iff.mp h
    have hF : σ₁.form = σ₂.form := eq_of_heq hF
    have hloc : ∀ i : ℕ, σ₁.local i = σ₂.local i := fun i => by simp [Shape.Key.local, hD]
    have hkf : ∀ i : Fin S.d, B.keyForm σ₁ i = B.keyForm σ₂ i := fun i => by
      simp only [Shape.Banks.keyForm, hloc, hF]
    refine key_ext hD hF (funext fun i => ?_) (funext fun p => ?_)
    · have e₁ := hs₁.2 i
      have e₂ := hs₂.2 i
      rw [hkf i, hloc i] at e₁
      exact Option.some_injective _ (e₁.symm.trans e₂)
    · by_cases hp : p ∈ σ₁.D
      · rw [hv₁.2 p hp, hv₂.2 p (hD ▸ hp)]
      · rw [← hs₁.1 p hp, hs₂.1 p (hD ▸ hp)]

open Classical in
/-- `freeVol ≤ W · Σ_D Π_i |F_{i, |D ∩ block i|}|`. -/
theorem freeVol_le :
    InputsWeight.freeVol B ≤
      2 ^ S.labelBits * ∑ D : Finset (Fin S.L), ∏ i : Fin S.d, (B.forms i (D ∩ S.block i).card).length := by
  classical
  set K := (S.keyList B).toFinset
  have h1 : InputsWeight.freeVol B = ∑ σ ∈ K, 2 ^ S.ell σ := by
    unfold InputsWeight.freeVol
    exact (List.sum_toFinset _ (Shape.keyList_nodup B)).symm
  have h2 : ∑ σ ∈ K, 2 ^ S.ell σ ≤ ∑ σ ∈ K, (univ.filter fun v => B.Src σ v).card :=
    sum_le_sum fun σ hσ => two_pow_ell_le B σ (List.mem_toFinset.mp hσ)
  have h3 : ∑ σ ∈ K, (univ.filter fun v => B.Src σ v).card =
      ∑ v : S.Label, (K.filter fun σ => B.Src σ v).card := by
    simp only [card_filter]
    exact sum_comm
  have h4 : ∑ v : S.Label, (K.filter fun σ => B.Src σ v).card ≤
      ∑ _v : S.Label, (formBox B).card := sum_le_sum fun v _ => src_keys_le B v
  rw [sum_const, card_univ, CountingLabels.card_label, smul_eq_mul, card_formBox] at h4
  rw [h1]
  exact h2.trans (h3.le.trans h4)

end Generic

/-! ## The concrete shape -/

theorem block_inter_sum (k : ℕ) (D : Finset (Fin (shape k).L)) :
    ∑ i : Fin (shape k).d, (D ∩ (shape k).block i).card = D.card := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (D ∩ (shape k).block i).card),
    card_eq_sum_card_fiberwise (f := (shape k).blk) (t := range (shape k).d)
      (fun p _ => mem_range.mpr ((shape k).blk_lt p))]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext p
  simp [Shape.block]

theorem forms_le (k i s : ℕ) :
    ((banks k).forms i s).length ≤ 2 ^ s * CountingLabels.Pn k ^ 2 := by
  have h1 := (shape k).greedyBanks_forms_length i s
  have hA : ∑ p ∈ (shape k).block i, (shape k).r p ≤ L k * (2 * beta k) :=
    (sum_le_sum_of_subset (subset_univ _)).trans (labelBits_le k)
  have hP : ∑ p ∈ (shape k).block i, (shape k).r p + 2 ≤ CountingLabels.Pn k ^ 2 := by
    unfold CountingLabels.Pn
    have : L k * (2 * beta k) + 2 ≤ (L k + 2 * beta k + 4) ^ 2 := by nlinarith
    omega
  have hs : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  calc ((banks k).forms i s).length ≤ 2 ^ s * (∑ p ∈ (shape k).block i, (shape k).r p + 1) + 1 := h1
    _ ≤ 2 ^ s * (∑ p ∈ (shape k).block i, (shape k).r p + 2) := by nlinarith
    _ ≤ 2 ^ s * CountingLabels.Pn k ^ 2 := Nat.mul_le_mul_left _ hP

theorem three_pow_L_le (k : ℕ) : 3 ^ L k ≤ 2 ^ beta k := by
  have h1 : L k ≤ Nat.log 3 (2 ^ beta k) := by
    show Policy.oddL (beta k) ≤ _
    unfold Policy.oddL; dsimp only; split_ifs <;> omega
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans
    (Nat.pow_log_le_self 3 (by positivity))

/-- The free volume of the concrete plan: `FV ≤ W · Pn^(2d) · 3^L`. -/
theorem FV_le_nat (k : ℕ) : InputsWeight.FV k ≤ W k * CountingLabels.Pn k ^ (2 * d k) * 3 ^ L k := by
  have h := freeVol_le (banks k)
  have hD : ∀ D : Finset (Fin (shape k).L),
      ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length ≤
        2 ^ D.card * CountingLabels.Pn k ^ (2 * d k) := by
    intro D
    calc ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length
        ≤ ∏ i : Fin (shape k).d, (2 ^ (D ∩ (shape k).block i).card * CountingLabels.Pn k ^ 2) :=
          prod_le_prod' fun i _ => forms_le k i _
      _ = 2 ^ D.card * CountingLabels.Pn k ^ (2 * d k) := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, block_inter_sum, prod_const, card_univ,
            Fintype.card_fin, ← pow_mul]
          congr 2
  have hsum : ∑ D : Finset (Fin (shape k).L), 2 ^ D.card = 3 ^ L k := by
    have := Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (univ : Finset (Fin (shape k).L))
    simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this]; rfl
  unfold InputsWeight.FV
  calc InputsWeight.freeVol (banks k)
      ≤ 2 ^ (shape k).labelBits * ∑ D : Finset (Fin (shape k).L),
          ∏ i : Fin (shape k).d, ((banks k).forms i (D ∩ (shape k).block i).card).length := h
    _ ≤ 2 ^ (shape k).labelBits * ∑ D : Finset (Fin (shape k).L),
          2 ^ D.card * CountingLabels.Pn k ^ (2 * d k) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun D _ => hD D)
    _ = W k * CountingLabels.Pn k ^ (2 * d k) * 3 ^ L k := by
        rw [← sum_mul, hsum]; unfold W labelBits; ring

/-- The free-volume hypothesis of `weight_le_of_freeVol`, with `c₀ = 2`. -/
theorem FV_le (k : ℕ) :
    (InputsWeight.FV k : ℝ) ≤ W k * poly k ^ (2 * (d k + 1)) * 2 ^ beta k := by
  have h := FV_le_nat k
  have h3 := three_pow_L_le k
  have hP : poly k = (CountingLabels.Pn k : ℝ) := by unfold poly CountingLabels.Pn; rfl
  have hP1 : (1 : ℝ) ≤ poly k := by have := InputsWeight.poly_ge k; linarith
  have hR : (InputsWeight.FV k : ℝ) ≤ W k * poly k ^ (2 * d k) * 2 ^ beta k := by
    rw [hP]
    have : InputsWeight.FV k ≤ W k * CountingLabels.Pn k ^ (2 * d k) * 2 ^ beta k :=
      h.trans (Nat.mul_le_mul_left _ h3)
    exact_mod_cast this
  refine hR.trans ?_
  have : poly k ^ (2 * d k) ≤ poly k ^ (2 * (d k + 1)) := pow_le_pow_right₀ hP1 (by omega)
  have hW : (0 : ℝ) ≤ W k := Nat.cast_nonneg _
  gcongr

/-- **`Inputs.weight_le`**: the callback weight is `poly^(c(d+1)) · 2^β`. -/
theorem weight_le : ∃ c : ℕ, ∀ᶠ k : ℕ in atTop,
    ((calls k).map fun u => AdaptiveDFT.AdaptiveRootFreeDriver.scale u /
      AdaptiveDFT.AdaptiveRootFreeDriver.scale k).sum ≤
      poly k ^ (c * (d k + 1)) * (2 : ℝ) ^ beta k :=
  InputsWeight.weight_le_of_freeVol 2 (Eventually.of_forall FV_le)

end
end Multiscale.FreeVolume


