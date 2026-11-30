-- Prove2me | solution 1 for Erdos274.Step4Closure.false_of_covering
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:27:12.151794+00:00
-- url     : https://prove2.me/submissions/751e13cf-1150-4e6f-939c-1408befd12c6

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Theorems.hex_b3.hex_52.Thm_Erdos274_Step4Closure_union_shift_bound
public import Theorems.hex_38.hex_ed.Thm_Erdos274_Step4Closure_prod_le_piBelow
public import Theorems.hex_e8.hex_68.Thm_Erdos274_Step4Closure_sum_le_sOrd
public import Theorems.hex_f1.hex_d9.Thm_Erdos274_ApexCharging_add_mem_shift_up
public import Theorems.hex_05.hex_43.Thm_Erdos274_ApexCharging_mem_up_of_mem
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_f4.hex_1e.Thm_Erdos274_DivisorWeight_coe_one_sub_ratioN
public import Theorems.hex_3b.hex_c1.Thm_Erdos274_DivisorWeight_smooth_pow
public import Theorems.hex_38.hex_9f.Thm_Erdos274_DivisorWeight_vec_le_iff
public import Theorems.hex_0c.hex_a0.Thm_Erdos274_DivisorWeight_w_vec
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_01.hex_4d.Thm_Erdos274_PrimeOrder_ordMod_pos
public import Theorems.hex_89.hex_9b.Thm_Erdos274_PrimeOrder_piBelow_nonneg
public import Theorems.hex_d9.hex_00.Thm_Erdos274_PrimeOrder_sOrd_nonneg
public import Theorems.hex_e9.hex_83.Thm_Erdos274_SevenJoin_W_up_heads_nonUniv_le
public import Theorems.hex_06.hex_d0.Thm_Erdos274_SevenJoin_injOn_vec_head_add_vec_loc
public import Theorems.hex_d8.hex_1e.Thm_Erdos274_SevenJoin_loc_dvd_card
public import Theorems.hex_57.hex_2f.Thm_Erdos274_SevenJoin_w_vec_head_add_vec_loc
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]
namespace Erdos274.Step4Closure
theorem _root_.solution [Finite G] [Group.IsSolvable G] [F.Normal] {p : ℕ}
    [hp : Fact p.Prime]
    (hpG : p ∣ Nat.card G) (hG : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ p)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty)
    (hCB : ∀ j ∈ nonUniv C F, p ∣ loc C F j ∨
      ∃ q, q.Prime ∧ q < p ∧ q ^ ordMod p q ∣ loc C F j)
    (hcrit : piBelow p * (sOrd p + 1 / ((p : ℚ) - 1)) < 1) : False := by
  classical
  have := Fintype.ofFinite G
  set n := Nat.card G with hndef
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  -- the prime coordinates
  let ι := {x // x ∈ n.primeFactors}
  let q : ι → ℕ := Subtype.val
  have hq : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors i.2
  have hqi : Function.Injective q := Subtype.val_injective
  have hsm : Smooth q n := ⟨hn0, fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hsml : ∀ j, Smooth q (loc C F j) := fun j ↦ hsm.of_dvd (loc_dvd_card C F j)
  -- the data
  set J := nonUniv C F with hJdef
  set hd : κ → ι → ℕ := fun j ↦ vec q (head C F j) with hhd_def
  set l : κ → ι → ℕ := fun j ↦ vec q (loc C F j) with hl_def
  have hwd : ∀ j, w (ratio q) (hd j + l j) = ((((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    w_vec_head_add_vec_loc C F hq hqi hsm
  set νN : ℝ≥0 := ∑ j ∈ J, ((C.parts j).index : ℝ≥0)⁻¹ with hνN
  have hνsum : ∑ j ∈ J, w (ratio q) (hd j + l j) = (νN : ℝ≥0∞) := by
    rw [hνN, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ hwd j
  -- Lemma O: `W(U) ≤ Π·ν`
  set HS := J.image hd with hHS
  have hLO : W (ratio q) (up (HS : Set (ι → ℕ))) ≤ (PiN q : ℝ≥0∞) * νN := by
    have hHS' : HS = (J.image (head C F)).image (vec q) := by
      rw [hHS, Finset.image_image]
      rfl
    rw [hHS']
    exact W_up_heads_nonUniv_le C F hq hqi hsm
  -- the shifts
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.out, hpG, hn0⟩
  have hsp : Smooth q p := hsm.of_dvd hpG
  set e₀ := vec q p with he₀
  set s : Finset ι := Finset.univ.filter fun i ↦ q i < p with hs
  set e : ι → ι → ℕ := fun i ↦ vec q (q i ^ ordMod p (q i)) with he
  have hse : ∀ i, Smooth q (q i ^ ordMod p (q i)) := fun i ↦ smooth_pow hq i _
  have hg : ∀ j ∈ J, hd j + l j ∈ shift e₀ (up (HS : Set (ι → ℕ))) ∪
      ⋃ i ∈ s, shift (e i) (up (HS : Set (ι → ℕ))) := by
    intro j hj
    have hhd : hd j ∈ up (HS : Set (ι → ℕ)) :=
      mem_up_of_mem (Finset.mem_coe.mpr (Finset.mem_image_of_mem hd hj))
    rcases hCB j hj with h | ⟨q', hq', hq'p, hdvd⟩
    · exact Or.inl (add_mem_shift_up hhd ((vec_le_iff hsp (hsml j).1).mpr h))
    · have hord : 0 < ordMod p q' :=
        ordMod_pos hp.out (Nat.not_dvd_of_pos_of_lt hq'.pos hq'p)
      have hq'n : q' ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq',
        ((dvd_pow_self q' hord.ne').trans hdvd).trans (loc_dvd_card C F j), hn0⟩
      refine Or.inr (mem_iUnion₂.2 ⟨⟨q', hq'n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'p⟩,
        add_mem_shift_up hhd ((vec_le_iff (hse ⟨q', hq'n⟩) (hsml j).1).mpr hdvd)⟩)
  have hinj : Set.InjOn (fun j ↦ hd j + l j) J := injOn_vec_head_add_vec_loc C F hq hqi hsm hdist
  have hkey := union_shift_bound (ratio q) (HS : Set (ι → ℕ)) e₀ s e J
    (fun j ↦ hd j + l j) hinj hg
  -- everything is finite
  set W₀ := W (ratio q) (up (HS : Set (ι → ℕ))) with hW₀
  have hW₀top : W₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hLO
  obtain ⟨WN, hWN⟩ : ∃ WN : ℝ≥0, W₀ = WN := ⟨W₀.toNNReal, (ENNReal.coe_toNNReal hW₀top).symm⟩
  have hw₀ : w (ratio q) e₀ = (((p : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := w_vec hq hqi hsp
  have hwe : ∀ i, w (ratio q) (e i) =
      ((((q i ^ ordMod p (q i) : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := fun i ↦ w_vec hq hqi (hse i)
  simp only [hνsum, hw₀, hwe, hWN] at hkey
  rw [hWN] at hLO
  norm_cast at hkey hLO
  -- to the reals
  have hkeyR := NNReal.coe_le_coe.mpr hkey
  have hLOR := NNReal.coe_le_coe.mpr hLO
  push_cast at hkeyR hLOR
  set S : ℝ := ∑ i ∈ s, ((q i : ℝ) ^ ordMod p (q i))⁻¹ with hS
  set νR : ℝ := (νN : ℝ) with hνR
  set Pr : ℝ := (PiN q : ℝ) with hPr
  have hk : νR + (p : ℝ)⁻¹ * S * WN ≤ ((p : ℝ)⁻¹ + S) * WN := by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
    exact hkeyR
  -- the constants
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hPi : Pr ≤ (piBelow p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by
    have h := prod_le_piBelow hp.out (Q := n.primeFactors) fun x hx ↦
      ⟨Nat.prime_of_mem_primeFactors hx,
        hG x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)⟩
    refine le_of_eq_of_le ?_ h
    rw [hPr, PiN, NNReal.coe_prod]
    rw [← Finset.prod_coe_sort n.primeFactors]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [NNReal.coe_inv, coe_one_sub_ratioN hq i]
  have hSle : S ≤ (sOrd p : ℝ) := by
    have h := sum_le_sOrd (p := p) (Q := n.primeFactors.filter (· < p)) fun x hx ↦
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    refine le_of_eq_of_le ?_ h
    rw [hS, hs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort n.primeFactors]
  have hcritR : (piBelow p : ℝ) * ((sOrd p : ℝ) + 1 / ((p : ℝ) - 1)) < 1 := by
    exact_mod_cast hcrit
  -- `ν > 0`
  have hνpos : 0 < νR := by
    rw [hνR, hνN, NNReal.coe_sum]
    exact Finset.sum_pos (fun i _ ↦ by
      have : (0 : ℝ) < (C.parts i).index := by
        exact_mod_cast Nat.pos_of_ne_zero (C.parts i).index_ne_zero_of_finite
      push_cast
      positivity) hne
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hW0 : (0 : ℝ) ≤ WN := WN.2
  have hPi0 : 0 ≤ (piBelow p : ℝ) := by exact_mod_cast piBelow_nonneg p
  -- `ν ≤ (1/p + (1 − 1/p)S)·W(U)`
  have hν1 : νR ≤ ((p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * S) * WN := by nlinarith
  have hc0 : 0 ≤ (p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * S := by
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith
  have hcPr : ((p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * S) * Pr < 1 := by
    have hpS : (p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * S ≤ (p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * (sOrd p : ℝ) := by
      have : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
        have := inv_le_one_of_one_le₀ hp1.le; linarith
      nlinarith
    have hPr0 : 0 ≤ Pr := NNReal.coe_nonneg _
    calc ((p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * S) * Pr
        ≤ ((p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * (sOrd p : ℝ)) *
            ((piBelow p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1))) := by
          apply mul_le_mul hpS hPi hPr0
          have := sOrd_nonneg p
          have : (0 : ℝ) ≤ (sOrd p : ℝ) := by exact_mod_cast this
          have : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
            have := inv_le_one_of_one_le₀ hp1.le; linarith
          positivity
      _ = (piBelow p : ℝ) * ((sOrd p : ℝ) + 1 / ((p : ℝ) - 1)) := by
          have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (p : ℝ) ≠ 0 := by linarith
          field_simp
          ring
      _ < 1 := hcritR
  have hWle : (WN : ℝ) ≤ Pr * νR := hLOR
  nlinarith [mul_le_mul_of_nonneg_left hWle hc0]
end Erdos274.Step4Closure
