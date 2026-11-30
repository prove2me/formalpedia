-- Prove2me | Definitions.hex_2f.hex_74.Def_IMCEPTAS_DpA
-- name    : IMCEPTAS_DpA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:53.405386+00:00
-- url     : https://prove2.me/theorems/2f7492f0-29df-4116-86d7-ceb25605ea76
-- title:
--   EPTAS for interval Max-Cut: dynamic program I (arithmetic, low-level loops)
-- statement:
--   The dynamic program of Section 5 of the source (Lemma 5.3) for the program of Theorem 1.1, part 1: arithmetic of cells, groups, the digits of the allowed sets $D_g$ and the mixed-radix row index, bounds and congruences of the table entries $F_C(x,t)$, the encoding of $-\infty$, and the low-level summation and table-initialisation procedures with their correctness and cost proofs in the `Light` language.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface
import Theorems.hex_5f.hex_4b.Thm_IntervalMaxCutEPTAS_Scheme_lemma_5_2
import Theorems.hex_fe.hex_46.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_9

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Classical

variable {n : ℕ}

theorem bigM_pos (n : ℕ) : 1 ≤ bigM n := Nat.one_le_two_pow

theorem bigM_le (n : ℕ) : bigM n ≤ 4 * n + 2 := by
  unfold bigM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 * n + 1) (by norm_num) (by omega)
    have h2 : 1 ≤ Nat.clog 2 (2 * n + 1) := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 (2 * n + 1) = c + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [hc] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]; omega

theorem four_bigM (n : ℕ) : 4 * bigM n = 2 ^ (Nat.clog 2 (2 * n + 1) + 2) := by
  unfold bigM; rw [pow_add]; ring

theorem log_le_of_cell (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) :
    Nat.log 2 C ≤ Nat.clog 2 (2 * n + 1) + 2 := by
  have : C < 2 ^ (Nat.clog 2 (2 * n + 1) + 3) := by
    have := four_bigM n; rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) this
  omega

theorem cellLen_eq' (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) :
    cellLen n C = 2 ^ (Nat.clog 2 (2 * n + 1) + 2 - Nat.log 2 C) := by
  unfold cellLen cellDepth
  rw [four_bigM, Nat.pow_div (log_le_of_cell n C hC hC') (by norm_num)]

theorem leaf_iff (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) :
    IsLeaf n C ↔ 4 * bigM n ≤ C := by
  unfold IsLeaf
  rw [cellLen_eq' n C hC hC']
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : Nat.log 2 C < Nat.clog 2 (2 * n + 1) + 2 := by
      apply Nat.log_lt_of_lt_pow (by omega); rw [← four_bigM]; exact hlt
    have h2 : 2 ≤ 2 ^ (Nat.clog 2 (2 * n + 1) + 2 - Nat.log 2 C) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro h
    have := log_le_of_cell n C hC hC'
    have : Nat.clog 2 (2 * n + 1) + 2 ≤ Nat.log 2 C := by
      apply Nat.le_log_of_pow_le (by norm_num); rw [← four_bigM]; exact h
    have : Nat.clog 2 (2 * n + 1) + 2 - Nat.log 2 C = 0 := by omega
    rw [this]; rfl

theorem child_lt (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) (hl : ¬ IsLeaf n C) :
    2 * C + 1 < 8 * bigM n := by
  rw [leaf_iff n C hC hC'] at hl; omega

variable (S : Setup n)

theorem own_sub (C : ℕ) : own S C ⊆ groups S := Finset.filter_subset _ _
theorem recent_sub (C : ℕ) : recent S C ⊆ groups S := Finset.filter_subset _ _
theorem old_sub (C : ℕ) : old S C ⊆ groups S := Finset.filter_subset _ _

theorem own_recent_disj (C : ℕ) (hC : 1 ≤ C) : Disjoint (own S C) (recent S C) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [own, recent, Finset.mem_filter] at h1 h2
  obtain ⟨k, hk, hk2⟩ := h2.2.1
  rw [h1.2] at hk2
  have : C / 2 ^ k < C := Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
  omega

theorem not_own_of_recent {C : ℕ} (hC : 1 ≤ C) {g : Fin n} (h : g ∈ recent S C) : g ∉ own S C :=
  fun h' => Finset.disjoint_left.1 (own_recent_disj S C hC) h' h

theorem card_own_recent (C : ℕ) (hC : 1 ≤ C) : (own S C).card + (recent S C).card ≤ n := by
  rw [← Finset.card_union_of_disjoint (own_recent_disj S C hC)]
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem gsize_le (g : Fin n) : gsize S g ≤ n := le_trans (Finset.card_le_univ _) (by simp)

theorem card_le_n (s : Finset (Fin n)) : s.card ≤ n := le_trans (Finset.card_le_univ _) (by simp)

variable (γ : ℝ)

theorem delta_pos' (g : Fin n) : 1 ≤ delta S γ g := le_max_left _ _

theorem mem_Dset_iff (g : Fin n) (x : ℕ) :
    x ∈ Dset S γ g ↔ x = gsize S g ∨ (x ≤ gsize S g ∧ delta S γ g ∣ x) := by
  simp only [Dset, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem Dset_le {g : Fin n} {x : ℕ} (h : x ∈ Dset S γ g) : x ≤ gsize S g := by
  rcases (mem_Dset_iff S γ g x).1 h with h | h <;> omega

theorem card_Dset (g : Fin n) :
    (Dset S γ g).card = gsize S g / delta S γ g + 1 +
      (if delta S γ g ∣ gsize S g then 0 else 1) := by
  set δ := delta S γ g with hδ
  set gs := gsize S g with hgs
  have hδ1 : 1 ≤ δ := delta_pos' S γ g
  have hfil : (Finset.range (gs + 1)).filter (fun x => δ ∣ x) =
      (Finset.range (gs / δ + 1)).image (fun k => k * δ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, k, rfl⟩
      refine ⟨k, ?_, by ring⟩
      have : k ≤ gs / δ := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, Dvd.intro_left k rfl⟩
      have : k ≤ gs / δ := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).1 this
      omega
  have hcard : ((Finset.range (gs / δ + 1)).image (fun k => k * δ)).card = gs / δ + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      simpa [Nat.mul_right_cancel_iff (by omega : 0 < δ)] using hab)]
    simp
  unfold Dset
  rw [← hδ, ← hgs, hfil]
  split_ifs with hd
  · rw [Finset.card_insert_of_mem (by
      rw [← hfil]; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hd⟩), hcard]
  · rw [Finset.card_insert_of_notMem, hcard]
    rw [← hfil]; simp only [Finset.mem_filter, Finset.mem_range, not_and]; intro; exact hd

theorem Dset_card_pos' (g : Fin n) : 1 ≤ (Dset S γ g).card :=
  Finset.card_pos.2 ⟨gsize S g, Finset.mem_insert_self _ _⟩

theorem dval_le (g : Fin n) (d : ℕ) : dval S γ g d ≤ gsize S g := min_le_right _ _

theorem dval_mem (g : Fin n) (d : ℕ) : dval S γ g d ∈ Dset S γ g := by
  rw [mem_Dset_iff]
  unfold dval
  rcases le_total (d * delta S γ g) (gsize S g) with h | h
  · rw [min_eq_left h]; right; exact ⟨h, Dvd.intro_left d rfl⟩
  · rw [min_eq_right h]; left; rfl

theorem dval_ddig {g : Fin n} {x : ℕ} (hx : x ∈ Dset S γ g) : dval S γ g (ddig S γ g x) = x := by
  have hc := card_Dset S γ g
  have hδ1 := delta_pos' S γ g
  unfold dval ddig
  set δ := delta S γ g
  set gs := gsize S g
  have hdm := Nat.div_add_mod gs δ
  have hml := Nat.mod_lt gs (show δ > 0 by omega)
  split_ifs with h
  · subst h
    apply min_eq_right
    rw [hc]
    split_ifs with hd
    · have := Nat.mod_eq_zero_of_dvd hd
      simp only [add_zero, Nat.add_sub_cancel]
      nlinarith
    · have : gs % δ ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
      simp only [Nat.add_sub_cancel]
      nlinarith
  · rcases (mem_Dset_iff S γ g x).1 hx with h' | ⟨h1, k, rfl⟩
    · exact absurd h' h
    · rw [Nat.mul_div_cancel_left _ (by omega)]
      show min (k * δ) gs = δ * k
      rw [min_eq_left (by nlinarith), mul_comm]

theorem ddig_dval {g : Fin n} {d : ℕ} (hd : d < (Dset S γ g).card) :
    ddig S γ g (dval S γ g d) = d := by
  have hc := card_Dset S γ g
  have hδ1 := delta_pos' S γ g
  unfold dval ddig
  set δ := delta S γ g
  set gs := gsize S g
  have hdm := Nat.div_add_mod gs δ
  have hml := Nat.mod_lt gs (show δ > 0 by omega)
  rcases lt_or_ge (d * δ) gs with h | h
  · rw [min_eq_left h.le, if_neg (by omega)]
    exact Nat.mul_div_cancel _ (by omega)
  · rw [min_eq_right h, if_pos rfl]
    rw [hc] at hd ⊢
    split_ifs at hd ⊢ with hdv
    · have h0 := Nat.mod_eq_zero_of_dvd hdv
      have : gs / δ ≤ d := by
        by_contra hlt; push Not at hlt
        have : (d + 1) * δ ≤ gs / δ * δ := Nat.mul_le_mul_right _ hlt
        nlinarith
      omega
    · have : gs % δ ≠ 0 := fun h0 => hdv (Nat.dvd_of_mod_eq_zero h0)
      have : gs / δ < d := by
        by_contra hlt; push Not at hlt
        have : d * δ ≤ gs / δ * δ := Nat.mul_le_mul_right _ hlt
        have : gs / δ * δ = δ * (gs / δ) := by ring
        omega
      omega

theorem ddig_lt_card' {g : Fin n} {x : ℕ} (hx : x ∈ Dset S γ g) :
    ddig S γ g x < (Dset S γ g).card := by
  have hc := card_Dset S γ g
  have hδ1 := delta_pos' S γ g
  unfold ddig
  split_ifs with h
  · have := Dset_card_pos' S γ g; omega
  · rcases (mem_Dset_iff S γ g x).1 hx with h' | ⟨h1, k, rfl⟩
    · exact absurd h' h
    · rw [Nat.mul_div_cancel_left _ (by omega)]
      have : k ≤ gsize S g / delta S γ g := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
      omega

theorem idxOf_append (x : Fin n → ℕ) (g : Fin n) :
    ∀ L : List (Fin n), idxOf S γ (L ++ [g]) x =
      idxOf S γ L x + (L.map (fun g => (Dset S γ g).card)).prod * ddig S γ g (x g)
  | [] => by simp [idxOf]
  | g' :: L => by
    simp only [List.cons_append, idxOf, List.map_cons, List.prod_cons]
    rw [idxOf_append x g L]; ring

theorem idxOf_lt' (x : Fin n → ℕ) :
    ∀ L : List (Fin n), (∀ g ∈ L, x g ∈ Dset S γ g) →
      idxOf S γ L x < (L.map (fun g => (Dset S γ g).card)).prod
  | [], _ => by simp [idxOf]
  | g :: gs, h => by
    have h1 := ddig_lt_card' S γ (h g (by simp))
    have h2 := idxOf_lt' x gs (fun g' hg' => h g' (by simp [hg']))
    simp only [idxOf, List.map_cons, List.prod_cons]
    have : (Dset S γ g).card * idxOf S γ gs x + (Dset S γ g).card ≤
        (Dset S γ g).card * (gs.map (fun g => (Dset S γ g).card)).prod := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem prod_pos (L : List (Fin n)) : 1 ≤ (L.map (fun g => (Dset S γ g).card)).prod := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons]
    have := Dset_card_pos' S γ g
    nlinarith

theorem prod_le_pow (L : List (Fin n)) (ω : ℕ) (h : ∀ g ∈ L, (Dset S γ g).card ≤ ω) :
    (L.map (fun g => (Dset S γ g).card)).prod ≤ ω ^ L.length := by
  induction L with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have h1 := h g (by simp)
    have h2 := ih (fun g' hg' => h g' (by simp [hg']))
    rw [mul_comm (ω ^ gs.length)]
    exact Nat.mul_le_mul h1 h2

theorem sum_sort {β : Type} [AddCommMonoid β] (s : Finset (Fin n)) (f : Fin n → β) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ g ∈ s, f g := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]

theorem length_sort' (s : Finset (Fin n)) : (s.sort (· ≤ ·)).length = s.card :=
  Finset.length_sort _

theorem mem_sort' (s : Finset (Fin n)) (g : Fin n) : g ∈ s.sort (· ≤ ·) ↔ g ∈ s :=
  Finset.mem_sort _

theorem nodup_sort' (s : Finset (Fin n)) : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _

theorem val_congr (C : ℕ) (T : Finset (Fin n)) (x x' : Fin n → ℕ)
    (h : ∀ g ∈ recent S C, x g = x' g) : val S C T x = val S C T x' := by
  unfold val
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  rw [h g hg]

theorem F_congr (C : ℕ) (x x' : Fin n → ℕ) (h : ∀ g ∈ recent S C, x g = x' g) (t : ℕ) :
    F S γ C x t = F S γ C x' t := by
  unfold F
  congr 1
  apply Finset.image_congr
  intro T _
  exact val_congr S C T x x' h

theorem val_nonneg (C : ℕ) (T : Finset (Fin n)) (x : Fin n → ℕ)
    (h : ∀ g ∈ recent S C, x g ≤ gsize S g) : 0 ≤ val S C T x := by
  unfold val
  apply add_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro g hg
  apply Finset.sum_nonneg
  intro v _
  have := h g hg
  split_ifs <;> omega

theorem val_le (C : ℕ) (T : Finset (Fin n)) (x : Fin n → ℕ)
    (h : ∀ g ∈ recent S C, x g ≤ gsize S g) :
    val S C T x ≤ (n : ℤ) ^ 2 + (n : ℤ) ^ 3 := by
  unfold val
  have h1 : ((T ×ˢ (VC S C \ T)).filter (fun p => (H S).Adj p.1 p.2)).card ≤ n * n := by
    calc _ ≤ (T ×ˢ (VC S C \ T)).card := Finset.card_filter_le _ _
      _ = T.card * (VC S C \ T).card := Finset.card_product _ _
      _ ≤ n * n := Nat.mul_le_mul (card_le_n T) (card_le_n _)
  have h1' : ((((T ×ˢ (VC S C \ T)).filter (fun p => (H S).Adj p.1 p.2)).card : ℕ) : ℤ) ≤
      (n : ℤ) * n := by exact_mod_cast h1
  have h2 : ∑ g ∈ recent S C, ∑ v ∈ (VC S C).filter (fun v => (H S).Adj v g),
      (if v ∈ T then (gsize S g : ℤ) - (x g : ℤ) else (x g : ℤ)) ≤
      ∑ g ∈ recent S C, ∑ v ∈ (VC S C).filter (fun v => (H S).Adj v g), (n : ℤ) := by
    apply Finset.sum_le_sum; intro g hg
    apply Finset.sum_le_sum; intro v _
    have := gsize_le S g
    have h' : (gsize S g : ℤ) ≤ n := by exact_mod_cast this
    have h'' : (x g : ℤ) ≤ gsize S g := by exact_mod_cast h g hg
    split_ifs <;> omega
  have h3 : ∑ g ∈ recent S C, ∑ v ∈ (VC S C).filter (fun v => (H S).Adj v g), (n : ℤ) ≤
      ∑ g ∈ recent S C, (n : ℤ) * n := by
    apply Finset.sum_le_sum; intro g _
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (((VC S C).filter (fun v => (H S).Adj v g)).card : ℤ) ≤ n := by
      exact_mod_cast card_le_n _
    nlinarith
  have h4 : ∑ g ∈ recent S C, (n : ℤ) * n ≤ (n : ℤ) ^ 3 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((recent S C).card : ℤ) ≤ n := by exact_mod_cast card_le_n _
    have : (0 : ℤ) ≤ n * n := by positivity
    nlinarith
  nlinarith

theorem F_bounds (C : ℕ) (x : Fin n → ℕ) (hx : IsBoundary S γ C x) (t : ℕ) (v : ℤ)
    (h : F S γ C x t = (v : WithBot ℤ)) : 0 ≤ v ∧ v ≤ (n : ℤ) ^ 2 + (n : ℤ) ^ 3 := by
  unfold F at h
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_max h)
  have hx' : ∀ g ∈ recent S C, x g ≤ gsize S g := fun g hg => Dset_le S γ (hx g hg)
  exact ⟨val_nonneg S C T x hx', val_le S C T x hx'⟩

theorem enc_bot : enc (⊥ : WithBot ℤ) = -1 := rfl
theorem enc_coe (v : ℤ) : enc (v : WithBot ℤ) = v := rfl

def encM (z : WithBot ℤ) : ℤ := max (-1) (z.unbotD (-1))

theorem encM_bot : encM (⊥ : WithBot ℤ) = -1 := by simp [encM]

theorem encM_ge (z : WithBot ℤ) : -1 ≤ encM z := le_max_left _ _

theorem encM_sup_coe (z : WithBot ℤ) (c : ℤ) : encM (z ⊔ (c : WithBot ℤ)) = max (encM z) c := by
  induction z using WithBot.recBotCoe with
  | bot => simp [encM]
  | coe v =>
    rw [← WithBot.coe_sup]
    simp only [encM, WithBot.unbotD_coe]
    show max (-1) (max v c) = max (max (-1) v) c
    omega

theorem encM_sup_bot (z : WithBot ℤ) : encM (z ⊔ ⊥) = encM z := by simp

theorem encM_eq_enc (z : WithBot ℤ) (h : ∀ v : ℤ, z = (v : WithBot ℤ) → 0 ≤ v) :
    encM z = enc z := by
  induction z using WithBot.recBotCoe with
  | bot => simp [encM, enc]
  | coe v =>
    have := h v rfl
    simp only [encM, enc, WithBot.unbotD_coe]; omega

theorem encM_le (z : WithBot ℤ) (B : ℤ) (hB : -1 ≤ B) (h : ∀ v : ℤ, z = (v : WithBot ℤ) → v ≤ B) :
    encM z ≤ B := by
  induction z using WithBot.recBotCoe with
  | bot => simp [encM]; omega
  | coe v =>
    have := h v rfl
    simp only [encM, WithBot.unbotD_coe]; omega

theorem sum_bound (s : Finset (Fin n)) (f : Fin n → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (h : ∀ g ∈ s, 0 ≤ f g ∧ f g ≤ B) : 0 ≤ ∑ g ∈ s, f g ∧ ∑ g ∈ s, f g ≤ n * B := by
  refine ⟨Finset.sum_nonneg (fun g hg => (h g hg).1), ?_⟩
  calc ∑ g ∈ s, f g ≤ ∑ g ∈ s, B := Finset.sum_le_sum (fun g hg => (h g hg).2)
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * B := by
      have : (s.card : ℤ) ≤ n := by exact_mod_cast card_le_n s
      nlinarith

theorem Loc_bounds (C : ℕ) (x y : Fin n → ℕ) (hy : ∀ g ∈ own S C, y g ≤ gsize S g)
    (hx : ∀ g ∈ recent S C, x g ≤ gsize S g) :
    0 ≤ Loc S C x y ∧ Loc S C x y ≤ 5 * ((n : ℤ) + 1) ^ 4 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hgs : ∀ g, (gsize S g : ℤ) ≤ n := fun g => by exact_mod_cast gsize_le S g
  have hy' : ∀ g ∈ own S C, (y g : ℤ) ≤ gsize S g := fun g hg => by exact_mod_cast hy g hg
  have hx' : ∀ g ∈ recent S C, (x g : ℤ) ≤ gsize S g := fun g hg => by exact_mod_cast hx g hg
  have hpos : ∀ g : Fin n, (0 : ℤ) ≤ y g := fun g => by positivity
  have hposx : ∀ g : Fin n, (0 : ℤ) ≤ x g := fun g => by positivity
  have h1 := sum_bound (own S C) (fun g => (y g : ℤ) * ((gsize S g : ℤ) - y g)) ((n : ℤ) * n)
    (by positivity) (fun g hg => by
      have := hy' g hg; have := hgs g; have := hpos g
      constructor <;> nlinarith)
  have h2 := sum_bound (own S C) (fun g => ∑ g' ∈ (own S C).filter (fun g' => g < g' ∧ GAdj S g g'),
      ((y g : ℤ) * ((gsize S g' : ℤ) - y g') + ((gsize S g : ℤ) - y g) * y g'))
    ((n : ℤ) * (2 * n * n)) (by positivity) (fun g hg => by
      apply sum_bound _ _ _ (by positivity)
      intro g' hg'
      have hg'o := (Finset.mem_filter.1 hg').1
      have := hy' g hg; have := hgs g; have := hpos g
      have := hy' g' hg'o; have := hgs g'; have := hpos g'
      constructor <;> nlinarith)
  have h3 := sum_bound (own S C) (fun g => ∑ g' ∈ (recent S C).filter (fun g' => GAdj S g g'),
      ((y g : ℤ) * ((gsize S g' : ℤ) - x g') + ((gsize S g : ℤ) - y g) * x g'))
    ((n : ℤ) * (2 * n * n)) (by positivity) (fun g hg => by
      apply sum_bound _ _ _ (by positivity)
      intro g' hg'
      have hg'o := (Finset.mem_filter.1 hg').1
      have := hy' g hg; have := hgs g; have := hpos g
      have := hx' g' hg'o; have := hgs g'; have := hposx g'
      constructor <;> nlinarith)
  unfold Loc
  constructor
  · linarith [h1.1, h2.1, h3.1]
  · have : (n : ℤ) * (n * n) + (n : ℤ) * (n * (2 * n * n)) + n * (n * (2 * n * n)) ≤
        5 * ((n : ℤ) + 1) ^ 4 := by nlinarith [pow_le_pow_left₀ hn (le_succ_self n) 4]
    linarith [h1.2, h2.2, h3.2]
  where le_succ_self (n : ℕ) : (n : ℤ) ≤ n + 1 := by omega

noncomputable def Gy (C : ℕ) (x y : Fin n → ℕ) (t : ℕ) : WithBot ℤ :=
  if IsLeaf n C then (if ysize S C y = t then ((Loc S C x y : ℤ) : WithBot ℤ) else ⊥)
  else (Finset.range (W S (2 * C) + 1)).sup (fun t0 => (Finset.range (W S (2 * C + 1) + 1)).sup
    (fun t1 => if ysize S C y + t0 + t1 = t then
      ((Loc S C x y : ℤ) : WithBot ℤ) + childTerm S γ C (2 * C) x y t0 +
        childTerm S γ C (2 * C + 1) x y t1 else ⊥))

theorem F_eq_Gy (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (hγ0 : 0 < γ) (hγ1 : γ < 1) (C : ℕ)
    (hC : IsCell n C) (x : Fin n → ℕ) (hx : IsBoundary S γ C x) (t : ℕ) (ht : t ≤ W S C) :
    F S γ C x t = (ownVecs S γ C).sup (fun y => Gy S γ C x y t) := by
  rw [lemma_5_2 S hb hθ γ hγ0 hγ1 C hC x hx t ht]
  unfold Gy
  split_ifs with hl
  · rfl
  · rw [Finset.sup_product_left]
    congr 1; funext y
    rw [Finset.sup_product_left]

theorem xChild_congr (C : ℕ) (x y y' : Fin n → ℕ) (h : ∀ g ∈ own S C, y g = y' g) :
    xChild S C x y = xChild S C x y' := by
  funext g; unfold xChild; split_ifs with hg
  · exact h g hg
  · rfl

theorem Gy_congr (C : ℕ) (x y y' : Fin n → ℕ) (h : ∀ g ∈ own S C, y g = y' g) (t : ℕ) :
    Gy S γ C x y t = Gy S γ C x y' t := by
  have hys : ysize S C y = ysize S C y' := Finset.sum_congr rfl h
  have hloc : Loc S C x y = Loc S C x y' := by
    unfold Loc
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl (fun g hg => by rw [h g hg])
      · apply Finset.sum_congr rfl; intro g hg
        apply Finset.sum_congr rfl; intro g' hg'
        rw [h g hg, h g' (Finset.mem_filter.1 hg').1]
    · apply Finset.sum_congr rfl; intro g hg
      apply Finset.sum_congr rfl; intro g' hg'
      rw [h g hg]
  have hc : ∀ C' t', childTerm S γ C C' x y t' = childTerm S γ C C' x y' t' := by
    intro C' t'; unfold childTerm; rw [xChild_congr S C x y y' h]
  unfold Gy
  simp only [hys, hloc, hc]

theorem Loc_xChild (C : ℕ) (hC : 1 ≤ C) (x y : Fin n → ℕ) :
    Loc S C (xChild S C x y) (xChild S C x y) = Loc S C x y := by
  have ho : ∀ g ∈ own S C, xChild S C x y g = y g := fun g hg => by simp [xChild, hg]
  have hr : ∀ g ∈ recent S C, xChild S C x y g = x g := fun g hg => by
    simp [xChild, not_own_of_recent S hC hg]
  unfold Loc
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl (fun g hg => by rw [ho g hg])
    · apply Finset.sum_congr rfl; intro g hg
      apply Finset.sum_congr rfl; intro g' hg'
      rw [ho g hg, ho g' (Finset.mem_filter.1 hg').1]
  · apply Finset.sum_congr rfl; intro g hg
    apply Finset.sum_congr rfl; intro g' hg'
    rw [ho g hg, hr g' (Finset.mem_filter.1 hg').1]

noncomputable def Ypre (C i : ℕ) (yv : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (ownVecs S γ C).filter (fun y => ∀ g ∈ (ownList S C).take i, y g = yv g)

theorem Ypre_zero (C : ℕ) (yv : Fin n → ℕ) : Ypre S γ C 0 yv = ownVecs S γ C := by
  unfold Ypre; simp

theorem mem_ownVecs (C : ℕ) (y : Fin n → ℕ) :
    y ∈ ownVecs S γ C ↔ ∀ g, y g ∈ (if g ∈ own S C then Dset S γ g else {0}) := by
  unfold ownVecs; exact Fintype.mem_piFinset

theorem Ypre_succ (C i : ℕ) (yv : Fin n → ℕ) (hi : i < (ownList S C).length) :
    Ypre S γ C i yv = (Finset.range (Dset S γ ((ownList S C)[i])).card).biUnion
      (fun d => Ypre S γ C (i + 1) (Function.update yv ((ownList S C)[i]) (dval S γ ((ownList S C)[i]) d))) := by
  have hnd : (ownList S C).Nodup := nodup_sort' (own S C)
  have htake : (ownList S C).take (i + 1) = (ownList S C).take i ++ [(ownList S C)[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have hgnot : (ownList S C)[i] ∉ (ownList S C).take i := by
    intro hm
    have hd := hnd
    rw [← List.take_append_drop i (ownList S C)] at hd
    have hmem : (ownList S C)[i] ∈ (ownList S C).drop i := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp⟩
    exact (List.nodup_append.1 hd).2.2 _ hm _ hmem rfl
  have hgown : (ownList S C)[i] ∈ own S C := (mem_sort' _ _).1 (List.getElem_mem hi)
  set g := (ownList S C)[i] with hg
  ext y
  simp only [Ypre, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, htake,
    List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hy, hpre⟩
    have hyg : y g ∈ Dset S γ g := by
      have := (mem_ownVecs S γ C y).1 hy g; rwa [if_pos hgown] at this
    refine ⟨ddig S γ g (y g), ddig_lt_card' S γ hyg, hy, ?_⟩
    rintro g' (hg' | rfl)
    · have : g' ≠ g := fun h => hgnot (h ▸ hg')
      rw [Function.update_of_ne this]; exact hpre g' hg'
    · rw [Function.update_self, dval_ddig S γ hyg]
  · rintro ⟨d, hd, hy, hpre⟩
    refine ⟨hy, fun g' hg' => ?_⟩
    have := hpre g' (Or.inl hg')
    have hne : g' ≠ g := fun h => hgnot (h ▸ hg')
    rwa [Function.update_of_ne hne] at this

theorem Ypre_full_sup (C : ℕ) (x yv : Fin n → ℕ) (hyv : ∀ g ∈ own S C, yv g ∈ Dset S γ g) (t : ℕ) :
    (Ypre S γ C (ownList S C).length yv).sup (fun y => Gy S γ C x y t) = Gy S γ C x yv t := by
  set y0 : Fin n → ℕ := fun g => if g ∈ own S C then yv g else 0
  have hy0 : y0 ∈ Ypre S γ C (ownList S C).length yv := by
    simp only [Ypre, Finset.mem_filter, List.take_length]
    refine ⟨(mem_ownVecs S γ C y0).2 (fun g => ?_), fun g hg => ?_⟩
    · by_cases hg : g ∈ own S C
      · simp [y0, hg, hyv g hg]
      · simp [y0, hg]
    · simp [y0, (mem_sort' _ _).1 hg]
  have hall : ∀ y ∈ Ypre S γ C (ownList S C).length yv, Gy S γ C x y t = Gy S γ C x yv t := by
    intro y hy
    simp only [Ypre, Finset.mem_filter, List.take_length] at hy
    exact Gy_congr S γ C x y yv (fun g hg => hy.2 g ((mem_sort' _ _).2 hg)) t
  apply le_antisymm
  · exact Finset.sup_le (fun y hy => le_of_eq (hall y hy))
  · rw [← hall y0 hy0]; exact Finset.le_sup (f := fun y => Gy S γ C x y t) hy0

theorem rec_child_sub (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) :
    recent S (2 * C + j) ⊆ recent S C ∪ own S C :=
  ((lemma_4_9 S hb hθ C hC).1 (2 * C + j) hl (by omega)).1

theorem on_sub (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) :
    old S (2 * C + j) \ old S C ⊆ recent S C :=
  ((lemma_4_9 S hb hθ C hC).1 (2 * C + j) hl (by omega)).2.1.2

theorem xChild_boundary (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) (x y : Fin n → ℕ) (hx : IsBoundary S γ C x)
    (hy : ∀ g ∈ own S C, y g ∈ Dset S γ g) : IsBoundary S γ (2 * C + j) (xChild S C x y) := by
  intro g hg
  rcases Finset.mem_union.1 (rec_child_sub S hb hθ C hC hl j hj hg) with h | h
  · simp only [xChild, not_own_of_recent S hC.1 h, if_false]; exact hx g h
  · simp only [xChild, h, if_true]; exact hy g h

theorem card_rec_child (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) :
    (recent S (2 * C + j)).card ≤ (own S C).card + (recent S C).card := by
  calc _ ≤ (recent S C ∪ own S C).card := Finset.card_le_card (rec_child_sub S hb hθ C hC hl j hj)
    _ ≤ (recent S C).card + (own S C).card := Finset.card_union_le _ _
    _ = _ := by ring

theorem card_on (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) :
    (old S (2 * C + j) \ old S C).card ≤ (recent S C).card :=
  Finset.card_le_card (on_sub S hb hθ C hC hl j hj)

theorem dU_eq (C C' : ℕ) :
    ((onList S C C').map (fun g => (gsize S g : ℤ))).sum = dU S C C' := by
  unfold onList dU; rw [sum_sort]

theorem dR_eq (C C' : ℕ) (x : Fin n → ℕ) :
    ((onList S C C').map (fun g => (x g : ℤ))).sum = dR S C C' x := by
  unfold onList dR; rw [sum_sort]

theorem dU_bounds (C C' : ℕ) : 0 ≤ dU S C C' ∧ dU S C C' ≤ (n : ℤ) * n := by
  unfold dU
  exact sum_bound _ _ _ (by positivity) (fun g _ => ⟨by positivity, by exact_mod_cast gsize_le S g⟩)

theorem dR_bounds (C C' : ℕ) (x : Fin n → ℕ) (hx : ∀ g ∈ old S C' \ old S C, x g ≤ gsize S g) :
    0 ≤ dR S C C' x ∧ dR S C C' x ≤ (n : ℤ) * n := by
  unfold dR
  exact sum_bound _ _ _ (by positivity)
    (fun g hg => ⟨by positivity, by exact_mod_cast le_trans (hx g hg) (gsize_le S g)⟩)

theorem ysize_eq (C : ℕ) (y : Fin n → ℕ) :
    ((ownList S C).map y).sum = ysize S C y := by
  unfold ownList ysize; rw [sum_sort]

end IntervalMaxCutEPTAS.Impl.F5
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def WordOk (lim : Limits) (n : ℕ) : Prop := (lim.space : ℤ) + 2 ^ 20 * ((n : ℤ) + 1) ^ 4 ≤ lim.word

theorem WordOk.big {lim : Limits} {n : ℕ} (h : WordOk lim n) :
    (lim.space : ℤ) + 2 ^ 20 * ((n : ℤ) + 1) ^ 4 ≤ lim.word := h

theorem WordOk.p4 {lim : Limits} {n : ℕ} (h : WordOk lim n) :
    (lim.space : ℤ) + 1000 * ((n : ℤ) + 1) ^ 4 ≤ lim.word := by
  have := h.big; have : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  linarith

theorem WordOk.p3 {lim : Limits} {n : ℕ} (h : WordOk lim n) :
    (lim.space : ℤ) + 1000 * ((n : ℤ) + 1) ^ 3 ≤ lim.word := by
  have := h.p4
  have : ((n : ℤ) + 1) ^ 3 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_right₀ (by omega) (by norm_num)
  linarith

theorem WordOk.p2 {lim : Limits} {n : ℕ} (h : WordOk lim n) :
    (lim.space : ℤ) + 1000 * ((n : ℤ) + 1) ^ 2 ≤ lim.word := by
  have := h.p4
  have : ((n : ℤ) + 1) ^ 2 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_right₀ (by omega) (by norm_num)
  linarith

theorem WordOk.lin {lim : Limits} {n : ℕ} (h : WordOk lim n) :
    (lim.space : ℤ) + 1000 * (n : ℤ) + 1000 ≤ lim.word := by
  have := h.p2
  have : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
  linarith

theorem WordOk.nn {lim : Limits} {n : ℕ} (h : WordOk lim n) :
    (lim.space : ℤ) + 1000 * ((n : ℤ) * n) + 1000 ≤ lim.word := by
  have := h.p2
  nlinarith

theorem tn2 (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
theorem tn3 (a b c : ℕ) : ((a : ℤ) + ((b : ℤ) + (c : ℤ))).toNat = a + (b + c) := by omega
theorem tn1 (a : ℕ) : ((a : ℤ)).toNat = a := by omega

theorem Ends.callG {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T T₁ : ℕ}
    {Q : State → Prop} {p : ℕ} {args : List Expr} {x : ℕ}
    {body s : Stmt} {vals : List ℤ} {R : (ℕ → ℤ) → ℤ → Prop}
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals) (hp : P[p]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ ≤ T)
    (hc : Ends lim P (d + 1) body ⟨frame vals, σ.mem⟩ T₁ (fun σ' => R σ'.mem (σ'.loc 0)))
    (h : ∀ σ'' : State, (∀ i, i ≠ x → σ''.loc i = σ.loc i) → R σ''.mem (σ''.loc x) →
      Ends lim P d s σ'' (T - ((args.map Expr.cost).sum + 2 + T₁)) Q) :
    Ends lim P d (.seq (.call p args x) s) σ T Q := by
  refine Ends.callB hargs hp hd hT ?_
  rw [hv]
  refine Ends.mono hc le_rfl ?_
  intro σ' hR
  apply h
  · intro i hi; simp [Function.update_of_ne hi]
  · simpa using hR

theorem Ends.callGL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T T₁ : ℕ}
    {Q : State → Prop} {p : ℕ} {args : List Expr} {x : ℕ}
    {body : Stmt} {vals : List ℤ} {R : (ℕ → ℤ) → ℤ → Prop}
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals) (hp : P[p]? = some body)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T₁ ≤ T)
    (hc : Ends lim P (d + 1) body ⟨frame vals, σ.mem⟩ T₁ (fun σ' => R σ'.mem (σ'.loc 0)))
    (h : ∀ σ'' : State, (∀ i, i ≠ x → σ''.loc i = σ.loc i) → R σ''.mem (σ''.loc x) → Q σ'') :
    Ends lim P d (.call p args x) σ T Q := by
  refine Ends.mono (Ends.call' hargs hp hd ?_) hT (fun _ h => h)
  rw [hv]
  refine Ends.mono hc le_rfl ?_
  intro σ' hR
  apply h
  · intro i hi; simp [Function.update_of_ne hi]
  · simpa using hR

def iSum : ℕ := 21

def bodySum : Stmt :=
  .seq (.set 3 (.const 0))
  (.seq (forL 4 (.const 0) (.var 1)
     (.seq (.set 5 (.op .add (.var 0) (.var 4)))
     (.seq (.set 6 (.load (.var 5)))
     (.seq (.set 5 (.op .add (.var 2) (.var 6)))
     (.seq (.set 7 (.load (.var 5)))
       (.set 3 (.op .add (.var 3) (.var 7))))))))
   (.set 0 (.var 3)))

theorem sum_spec {lim : Limits} {P : Program} {d : ℕ} (hP : P[iSum]? = some bodySum)
    (mem : ℕ → ℤ) (base arr : ℕ) (L : List (Fin n)) (f : Fin n → ℤ) (hW : WordOk lim n)
    (hL : ArrL mem base L) (hbase : base + L.length ≤ lim.space) (harr : arr + n ≤ lim.space)
    (hlen : L.length ≤ n) (hf : ∀ g ∈ L, mem (arr + g) = f g)
    (hB : ∀ g ∈ L, 0 ≤ f g ∧ f g ≤ n) :
    Ends lim P d bodySum ⟨frame [(base : ℤ), (L.length : ℤ), (arr : ℤ)], mem⟩ (30 * (L.length + 1))
      (fun σ' => σ'.loc 0 = (L.map f).sum ∧ σ'.mem = mem) := by
  have hWl := hW.lin
  have hWn := hW.nn
  set len := L.length with hlenD
  unfold bodySum
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.forB (B := 18) 0 len
    (fun j σ => σ.loc 0 = base ∧ σ.loc 1 = len ∧ σ.loc 2 = arr ∧ σ.loc 4 = j ∧
      σ.loc 3 = ((L.map f).take j).sum ∧ 0 ≤ σ.loc 3 ∧ σ.loc 3 ≤ j * n ∧ σ.mem = mem)
    (by simp; omega) (by simp) (Nat.zero_le _) (by push_cast; nlinarith) ?_ ?_ ?_ ?_ ?_
  · simp [State.setv, Function.update_apply, frame]
  · rintro j σ - hj ⟨h0, h1, h2, h4, h3, -, -, hm⟩
    exact ⟨h4, by simp, by simp [h1]⟩
  · rintro j σ - hj ⟨h0, h1, h2, h4, h3, hs0, hs1, hm⟩
    have hjL : j < L.length := hj
    have hgL : L[j] ∈ L := List.getElem_mem hjL
    have hLj := hL j hjL
    have hgn := (L[j]).isLt
    have hfb := hB _ hgL
    have hfv := hf _ hgL
    refine Ends.setB (by simp [h0, h4, abs_le]; constructor <;> omega) (by simp) ?_
    refine Ends.setB (by simp [Limits.Addr, h0, h4]; omega) (by simp) ?_
    refine Ends.setB ?_ (by simp) ?_
    · simp [State.setv, Function.update_apply, h2, h0, h4, hm, tn2, hLj, abs_le]; constructor <;> omega
    refine Ends.setB ?_ (by simp) ?_
    · simp [State.setv, Function.update_apply, Limits.Addr, h2, h0, h4, hm, tn2, hLj]; omega
    refine Ends.setL ?_ (by simp) ?_
    · simp [State.setv, Function.update_apply, h2, h0, h4, hm, tn2, hLj, hfv, abs_le]
      have : (j : ℤ) * n ≤ (n : ℤ) * n := by
        have : (j : ℤ) ≤ n := by omega
        nlinarith
      constructor <;> nlinarith
    · simp only [State.setv, Function.update_apply, Expr.val]
      simp [h0, h1, h2, h4, h3, hm, tn2, hLj, hfv]
      have hsum : ((L.map f).take (j + 1)).sum = ((L.map f).take j).sum + f L[j] := by
        rw [List.sum_take_succ _ _ (by simpa using hjL)]; simp
      refine ⟨by rw [hsum], ?_, ?_⟩
      · rw [← h3]; omega
      · rw [← h3]; push_cast; nlinarith
  · simp [forOv]; omega
  · rintro σ ⟨h0, h1, h2, h4, h3, -, -, hm⟩
    refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
    simp [State.setv, h3, hm, hlenD, List.take_of_length_le]

def iT1 : ℕ := 22

def bodyT1 : Stmt :=
  forL 8 (.const 0) (.op .add (.var 5) (.const 1))
    (.seq (.set 9 (.op .add (.var 1) (.var 8)))
     (.ite (.lt (.var 9) (.op .add (.var 3) (.const 1)))
       (.seq (.set 10 (.op .add (.var 4) (.var 8)))
       (.seq (.set 11 (.load (.var 10)))
        (.ite (.lt (.var 11) (.const 0)) .skip
          (.seq (.set 12 (.op .add (.op .add (.op .add (.var 0) (.var 11))
                    (.op .mul (.var 8) (.var 6))) (.op .mul (.op .sub (.var 5) (.var 8)) (.var 7))))
          (.seq (.set 10 (.op .add (.var 2) (.var 9)))
          (.seq (.set 13 (.load (.var 10)))
            (.ite (.lt (.var 13) (.var 12)) (.store (.var 10) (.var 12)) .skip)))))))
       .skip))

noncomputable def termT1 (c0 : ℤ) (s0 W1 : ℕ) (a1 r1 : ℤ) (F1 : ℕ → WithBot ℤ) (t t1 : ℕ) :
    WithBot ℤ :=
  if s0 + t1 = t then
    (c0 : WithBot ℤ) + (F1 t1 + (((t1 : ℤ) * a1 + ((W1 : ℤ) - t1) * r1 : ℤ) : WithBot ℤ))
  else ⊥

theorem sup_range_succ' (F : ℕ → WithBot ℤ) (j : ℕ) :
    (Finset.range (j + 1)).sup F = F j ⊔ (Finset.range j).sup F := by
  rw [Finset.range_add_one, Finset.sup_insert]

theorem enc_neg_iff (z : WithBot ℤ) (h : ∀ v : ℤ, z = (v : WithBot ℤ) → 0 ≤ v) :
    enc z < 0 ↔ z = ⊥ := by
  induction z using WithBot.recBotCoe with
  | bot => simp [enc]
  | coe v => have := h v rfl; simp [enc]; omega

theorem mul_bound (x y X Y : ℤ) (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

theorem upd_comm (Z prev c : WithBot ℤ) : Z ⊔ (c ⊔ prev) = (Z ⊔ prev) ⊔ c := by
  rw [sup_comm c prev, ← sup_assoc]

theorem termT1_hit (c0 : ℤ) (s0 W1 : ℕ) (a1 r1 : ℤ) (F1 : ℕ → WithBot ℤ) (t j : ℕ) (v : ℤ)
    (ht : s0 + j = t) (hv : F1 j = (v : WithBot ℤ)) :
    termT1 c0 s0 W1 a1 r1 F1 t j = ((c0 + v + j * a1 + ((W1 : ℤ) - j) * r1 : ℤ) : WithBot ℤ) := by
  simp only [termT1, if_pos ht, hv, ← WithBot.coe_add]
  congr 1; ring

theorem termT1_miss (c0 : ℤ) (s0 W1 : ℕ) (a1 r1 : ℤ) (F1 : ℕ → WithBot ℤ) (t j : ℕ)
    (ht : s0 + j ≠ t) : termT1 c0 s0 W1 a1 r1 F1 t j = ⊥ := by
  simp only [termT1, if_neg ht]

theorem T1_spec {lim : Limits} {P : Program} {d : ℕ} (hP : P[iT1]? = some bodyT1)
    (mem : ℕ → ℤ) (c0 : ℤ) (s0 row Wc base1 W1 : ℕ) (a1 r1 : ℤ)
    (F1 : ℕ → WithBot ℤ) (Z : ℕ → WithBot ℤ) (hW : WordOk lim n)
    (hc0 : |c0| ≤ 10 * ((n : ℤ) + 1) ^ 4) (hs0 : s0 ≤ 2 * (n + 1) ^ 2) (hWc : Wc ≤ n)
    (hW1 : W1 ≤ n) (ha1 : |a1| ≤ 2 * ((n : ℤ) + 1) ^ 2) (hr1 : |r1| ≤ ((n : ℤ) + 1) ^ 2)
    (hrow : row + Wc < lim.space) (hdis : base1 + W1 < row)
    (hF1 : ∀ t1 ≤ W1, mem (base1 + t1) = enc (F1 t1))
    (hF1b : ∀ t1 ≤ W1, ∀ v : ℤ, F1 t1 = (v : WithBot ℤ) → 0 ≤ v ∧ v ≤ ((n : ℤ) + 1) ^ 3)
    (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d bodyT1 ⟨frame [c0, (s0 : ℤ), (row : ℤ), (Wc : ℤ), (base1 : ℤ), (W1 : ℤ), a1, r1],
      mem⟩ (70 * (W1 + 1) + 10)
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) =
          encM (Z t ⊔ (Finset.range (W1 + 1)).sup (termT1 c0 s0 W1 a1 r1 F1 t))) ∧
        ∀ a, (a < row ∨ row + Wc < a) → σ'.mem a = mem a) := by
  have hWl := hW.lin
  have hW4 := hW.p4
  have hn1 : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
  have hn2 : ((n : ℤ) + 1) ^ 2 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn3 : ((n : ℤ) + 1) ^ 3 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn1' : ((n : ℤ) + 1) ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
  have hs0' : (s0 : ℤ) ≤ 2 * ((n : ℤ) + 1) ^ 2 := by exact_mod_cast hs0
  have hWc' : (Wc : ℤ) ≤ n := by exact_mod_cast hWc
  have hW1' : (W1 : ℤ) ≤ n := by exact_mod_cast hW1
  rw [abs_le] at hc0 ha1 hr1
  unfold bodyT1
  refine Ends.forL' (B := 50) 0 (W1 + 1)
    (fun j σ => σ.loc 0 = c0 ∧ σ.loc 1 = s0 ∧ σ.loc 2 = row ∧ σ.loc 3 = Wc ∧ σ.loc 4 = base1 ∧
      σ.loc 5 = W1 ∧ σ.loc 6 = a1 ∧ σ.loc 7 = r1 ∧ σ.loc 8 = j ∧
      (∀ t ≤ Wc, σ.mem (row + t) = encM (Z t ⊔ (Finset.range j).sup (termT1 c0 s0 W1 a1 r1 F1 t))) ∧
      ∀ a, (a < row ∨ row + Wc < a) → σ.mem a = mem a)
    (by simp; omega) (by simp) (Nat.zero_le _) (by push_cast; nlinarith) ?_ ?_ ?_ ?_ ?_
  · simp only [State.setv, Function.update_apply, frame, stdArgs]
    simp
    exact hZ
  · rintro j σ - hj ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩
    refine ⟨h8, ?_, by simp [h5]⟩
    simp [h5, abs_le]; constructor <;> omega
  · rintro j σ - hj ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hrw, hfr⟩
    have hj' : j ≤ W1 := by omega
    have hjz : (j : ℤ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have hmb : σ.mem (base1 + j) = enc (F1 j) := by
      rw [hfr _ (Or.inl (by omega))]; exact hF1 j hj'
    have hF1n : ∀ v : ℤ, F1 j = (v : WithBot ℤ) → 0 ≤ v := fun v hv => (hF1b j hj' v hv).1
    refine Ends.setB (by simp [h1, h8, abs_le]; constructor <;> omega) (by simp) ?_
    refine Ends.iteL ?_ (by simp) ?_ ?_
    · simp [State.setv, Function.update_apply, h3, abs_le]; constructor <;> omega
    · intro hlt
      simp [State.setv, Function.update_apply, h1, h3, h8, Cond.Holds] at hlt
      refine Ends.setB ?_ (by simp) ?_
      · simp [State.setv, Function.update_apply, h4, h8, abs_le]; constructor <;> omega
      refine Ends.setB ?_ (by simp) ?_
      · simp [State.setv, Function.update_apply, Limits.Addr, h4, h8]; omega
      refine Ends.iteL ?_ (by simp) ?_ ?_
      · simp; omega
      · intro hneg
        simp [State.setv, Function.update_apply, h4, h8, tn2, Cond.Holds] at hneg
        have hbot : F1 j = ⊥ := (enc_neg_iff _ hF1n).1 (by
          have := hmb; push_cast at this; rw [← this]; exact_mod_cast hneg)
        refine Ends.skip' ?_
        simp only [State.setv, Function.update_apply]
        simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
        refine ⟨fun t ht => ?_, fun a ha => hfr a ha⟩
        rw [hrw t ht, sup_range_succ']
        have : termT1 c0 s0 W1 a1 r1 F1 t j = ⊥ := by
          unfold termT1; split_ifs <;> simp [hbot]
        rw [this, bot_sup_eq]
      · intro hnn
        simp [State.setv, Function.update_apply, h4, h8, tn2, Cond.Holds] at hnn
        rw [hmb] at hnn
        obtain ⟨v, hv⟩ : ∃ v : ℤ, F1 j = (v : WithBot ℤ) := by
          cases h : F1 j with
          | bot => rw [h] at hnn; simp [enc] at hnn
          | coe v => exact ⟨v, rfl⟩
        have hvb := hF1b j hj' v hv
        have hev : enc (F1 j) = v := by rw [hv]; rfl
        have hja : |(j : ℤ) * a1| ≤ ((n : ℤ) + 1) * (2 * ((n : ℤ) + 1) ^ 2) :=
          mul_bound _ _ _ _ (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; exact ha1)
        have hjr : |((W1 : ℤ) - j) * r1| ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) ^ 2) :=
          mul_bound _ _ _ _ (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; exact hr1)
        have e3 : ((n : ℤ) + 1) * (2 * ((n : ℤ) + 1) ^ 2) = 2 * ((n : ℤ) + 1) ^ 3 := by ring
        have e3' : ((n : ℤ) + 1) * (((n : ℤ) + 1) ^ 2) = ((n : ℤ) + 1) ^ 3 := by ring
        rw [e3, abs_le] at hja; rw [e3', abs_le] at hjr
        obtain ⟨hja1, hja2⟩ := hja
        obtain ⟨hjr1, hjr2⟩ := hjr
        obtain ⟨hvb1, hvb2⟩ := hvb
        obtain ⟨hc01, hc02⟩ := hc0
        set cand : ℤ := c0 + v + j * a1 + ((W1 : ℤ) - j) * r1 with hcand
        refine Ends.setB ?_ (by simp) ?_
        · simp [State.setv, Function.update_apply, h0, h4, h5, h6, h7, h8, tn2, hmb, hev, abs_le,
            -abs_mul]
          constructorm* _ ∧ _ <;> linarith
        refine Ends.setB ?_ (by simp) ?_
        · simp [State.setv, Function.update_apply, h1, h2, h8, abs_le]; constructor <;> omega
        refine Ends.setB ?_ (by simp) ?_
        · simp [State.setv, Function.update_apply, Limits.Addr, h1, h2, h8]; omega
        have hcur := hrw (s0 + j) (by omega)
        refine Ends.iteL ?_ (by simp) ?_ ?_
        · simp
        · intro hlt2
          refine Ends.storeL (by simp) (by simp) ?_ (by simp) ?_
          · simp [State.setv, Function.update_apply, Limits.Addr, h1, h2, h8]; omega
          simp only [State.setv, State.setm, Function.update_apply, Expr.val]
          simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, tn2, tn3, hmb, hev, Cond.Holds] at hlt2 ⊢
          refine ⟨fun t ht => ?_, fun a ha => ?_⟩
          · split_ifs with htt
            · have : t = s0 + j := by omega
              subst this
              rw [sup_range_succ', termT1_hit c0 s0 W1 a1 r1 F1 _ j v rfl hv, upd_comm,
                encM_sup_coe, ← hcur]
              exact (max_eq_right (by linarith)).symm
            · rw [hrw t ht, sup_range_succ', termT1_miss c0 s0 W1 a1 r1 F1 t j (by omega),
                bot_sup_eq]
          · rw [if_neg (by omega)]; exact hfr a ha
        · intro hge2
          refine Ends.skip' ?_
          simp only [State.setv, Function.update_apply]
          simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, tn2, tn3, hmb, hev, Cond.Holds] at hge2 ⊢
          refine ⟨fun t ht => ?_, fun a ha => hfr a ha⟩
          by_cases htt : t = s0 + j
          · subst htt
            rw [hrw _ ht, sup_range_succ', termT1_hit c0 s0 W1 a1 r1 F1 _ j v rfl hv, upd_comm,
              encM_sup_coe]
            exact (max_eq_left (by rw [← hcur]; linarith)).symm
          · rw [hrw t ht, sup_range_succ', termT1_miss c0 s0 W1 a1 r1 F1 t j (by omega),
              bot_sup_eq]
    · intro hge
      simp [State.setv, Function.update_apply, h1, h3, h8, Cond.Holds] at hge
      refine Ends.skip' ?_
      simp only [State.setv, Function.update_apply]
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
      refine ⟨fun t ht => ?_, fun a ha => hfr a ha⟩
      rw [hrw t ht, sup_range_succ']
      have : termT1 c0 s0 W1 a1 r1 F1 t j = ⊥ := by
        unfold termT1; rw [if_neg (by omega)]
      rw [this, bot_sup_eq]
  · simp [forOv]; omega
  · rintro σ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hrw, hfr⟩
    exact ⟨hrw, hfr⟩

def iT0 : ℕ := 23

def bodyT0 : Stmt :=
  forL 12 (.const 0) (.op .add (.var 5) (.const 1))
    (.seq (.set 13 (.op .add (.var 4) (.var 12)))
    (.seq (.set 14 (.load (.var 13)))
     (.ite (.lt (.var 14) (.const 0)) .skip
       (.seq (.set 15 (.op .add (.op .add (.op .add (.var 0) (.var 14))
                (.op .mul (.var 12) (.var 6))) (.op .mul (.op .sub (.var 5) (.var 12)) (.var 7))))
       (.seq (.set 16 (.op .add (.var 1) (.var 12)))
         (.call iT1 [.var 15, .var 16, .var 2, .var 3, .var 8, .var 9, .var 10, .var 11] 17))))))

noncomputable def termT0 (loc : ℤ) (sy W0 W1 : ℕ) (a0 r0 a1 r1 : ℤ) (F0 F1 : ℕ → WithBot ℤ)
    (t t0 t1 : ℕ) : WithBot ℤ :=
  if sy + t0 + t1 = t then
    (loc : WithBot ℤ) + (F0 t0 + (((t0 : ℤ) * a0 + ((W0 : ℤ) - t0) * r0 : ℤ) : WithBot ℤ)) +
      (F1 t1 + (((t1 : ℤ) * a1 + ((W1 : ℤ) - t1) * r1 : ℤ) : WithBot ℤ))
  else ⊥

theorem termT0_bot (loc : ℤ) (sy W0 W1 : ℕ) (a0 r0 a1 r1 : ℤ) (F0 F1 : ℕ → WithBot ℤ)
    (t t0 t1 : ℕ) (h : F0 t0 = ⊥) : termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0 t1 = ⊥ := by
  unfold termT0; split_ifs <;> simp [h]

theorem termT0_coe (loc : ℤ) (sy W0 W1 : ℕ) (a0 r0 a1 r1 : ℤ) (F0 F1 : ℕ → WithBot ℤ)
    (t t0 t1 : ℕ) (v : ℤ) (h : F0 t0 = (v : WithBot ℤ)) :
    termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0 t1 =
      termT1 (loc + v + t0 * a0 + ((W0 : ℤ) - t0) * r0) (sy + t0) W1 a1 r1 F1 t t1 := by
  unfold termT0 termT1
  rw [h]
  split_ifs with h1
  · rw [← WithBot.coe_add, ← WithBot.coe_add]
    congr 2; ring
  · rfl

theorem T0_spec {lim : Limits} {P : Program} {d : ℕ} (hP0 : P[iT0]? = some bodyT0)
    (hP1 : P[iT1]? = some bodyT1) (hd : d < lim.depth)
    (mem : ℕ → ℤ) (loc : ℤ) (sy row Wc base0 W0 base1 W1 : ℕ) (a0 r0 a1 r1 : ℤ)
    (F0 F1 : ℕ → WithBot ℤ) (Z : ℕ → WithBot ℤ) (hW : WordOk lim n)
    (hloc : |loc| ≤ 5 * ((n : ℤ) + 1) ^ 4) (hsy : sy ≤ (n + 1) ^ 2) (hWc : Wc ≤ n)
    (hW0 : W0 ≤ n) (hW1 : W1 ≤ n)
    (ha0 : |a0| ≤ 2 * ((n : ℤ) + 1) ^ 2) (hr0 : |r0| ≤ ((n : ℤ) + 1) ^ 2)
    (ha1 : |a1| ≤ 2 * ((n : ℤ) + 1) ^ 2) (hr1 : |r1| ≤ ((n : ℤ) + 1) ^ 2)
    (hrow : row + Wc < lim.space) (hdis0 : base0 + W0 < row) (hdis1 : base1 + W1 < row)
    (hF0 : ∀ t0 ≤ W0, mem (base0 + t0) = enc (F0 t0))
    (hF0b : ∀ t0 ≤ W0, ∀ v : ℤ, F0 t0 = (v : WithBot ℤ) → 0 ≤ v ∧ v ≤ ((n : ℤ) + 1) ^ 3)
    (hF1 : ∀ t1 ≤ W1, mem (base1 + t1) = enc (F1 t1))
    (hF1b : ∀ t1 ≤ W1, ∀ v : ℤ, F1 t1 = (v : WithBot ℤ) → 0 ≤ v ∧ v ≤ ((n : ℤ) + 1) ^ 3)
    (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d bodyT0 ⟨frame [loc, (sy : ℤ), (row : ℤ), (Wc : ℤ), (base0 : ℤ), (W0 : ℤ), a0, r0,
      (base1 : ℤ), (W1 : ℤ), a1, r1], mem⟩ (150 * ((W0 + 1) * (W1 + 1)) + 10)
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔ (Finset.range (W0 + 1)).sup
          (fun t0 => (Finset.range (W1 + 1)).sup (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0)))) ∧
        ∀ a, (a < row ∨ row + Wc < a) → σ'.mem a = mem a) := by
  have hWl := hW.lin
  have hW4 := hW.p4
  have hn1 : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
  have hn2 : ((n : ℤ) + 1) ^ 2 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn3 : ((n : ℤ) + 1) ^ 3 ≤ ((n : ℤ) + 1) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn1' : ((n : ℤ) + 1) ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
  have hW0' : (W0 : ℤ) ≤ n := by exact_mod_cast hW0
  rw [abs_le] at hloc ha0 hr0
  obtain ⟨hl1, hl2⟩ := hloc
  unfold bodyT0
  refine Ends.forL' (B := 60 + 70 * (W1 + 1)) 0 (W0 + 1)
    (fun j σ => σ.loc 0 = loc ∧ σ.loc 1 = sy ∧ σ.loc 2 = row ∧ σ.loc 3 = Wc ∧ σ.loc 4 = base0 ∧
      σ.loc 5 = W0 ∧ σ.loc 6 = a0 ∧ σ.loc 7 = r0 ∧ σ.loc 8 = base1 ∧ σ.loc 9 = W1 ∧
      σ.loc 10 = a1 ∧ σ.loc 11 = r1 ∧ σ.loc 12 = j ∧
      (∀ t ≤ Wc, σ.mem (row + t) = encM (Z t ⊔ (Finset.range j).sup
          (fun t0 => (Finset.range (W1 + 1)).sup (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0)))) ∧
      ∀ a, (a < row ∨ row + Wc < a) → σ.mem a = mem a)
    (by simp; omega) (by simp) (Nat.zero_le _) (by push_cast; nlinarith) ?_ ?_ ?_ ?_ ?_
  · simp only [State.setv, Function.update_apply, frame]
    simp
    exact hZ
  · rintro j σ - hj ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, -⟩
    refine ⟨h12, ?_, by simp [h5]⟩
    simp [h5, abs_le]; constructor <;> omega
  · rintro j σ - hj ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hrw, hfr⟩
    have hj' : j ≤ W0 := by omega
    have hjz : (j : ℤ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have hmb : σ.mem (base0 + j) = enc (F0 j) := by
      rw [hfr _ (Or.inl (by omega))]; exact hF0 j hj'
    have hF0n : ∀ v : ℤ, F0 j = (v : WithBot ℤ) → 0 ≤ v := fun v hv => (hF0b j hj' v hv).1
    refine Ends.setB (by simp [h4, h12, abs_le]; constructor <;> omega) (by simp; omega) ?_
    refine Ends.setB ?_ (by simp; omega) ?_
    · simp [State.setv, Function.update_apply, Limits.Addr, h4, h12]; omega
    refine Ends.iteL (by simp; omega) (by simp; omega) ?_ ?_
    · intro hneg
      simp [State.setv, Function.update_apply, h4, h12, tn2, Cond.Holds] at hneg
      have hbot : F0 j = ⊥ := (enc_neg_iff _ hF0n).1 (by rw [← hmb]; exact hneg)
      refine Ends.skip' ?_
      simp only [State.setv, Function.update_apply]
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
      refine ⟨fun t ht => ?_, fun a ha => hfr a ha⟩
      rw [hrw t ht, sup_range_succ']
      have : (Finset.range (W1 + 1)).sup (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t j) = ⊥ := by
        apply Finset.sup_eq_bot_iff _ _ |>.2
        intro t1 _; exact termT0_bot loc sy W0 W1 a0 r0 a1 r1 F0 F1 t j t1 hbot
      rw [this, bot_sup_eq]
    · intro hnn
      simp [State.setv, Function.update_apply, h4, h12, tn2, Cond.Holds] at hnn
      rw [hmb] at hnn
      obtain ⟨v, hv⟩ : ∃ v : ℤ, F0 j = (v : WithBot ℤ) := by
        cases h : F0 j with
        | bot => rw [h] at hnn; simp [enc] at hnn
        | coe v => exact ⟨v, rfl⟩
      have hvb := hF0b j hj' v hv
      have hev : enc (F0 j) = v := by rw [hv]; rfl
      have hja : |(j : ℤ) * a0| ≤ ((n : ℤ) + 1) * (2 * ((n : ℤ) + 1) ^ 2) :=
        mul_bound _ _ _ _ (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; exact ha0)
      have hjr : |((W0 : ℤ) - j) * r0| ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) ^ 2) :=
        mul_bound _ _ _ _ (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; exact hr0)
      have e3 : ((n : ℤ) + 1) * (2 * ((n : ℤ) + 1) ^ 2) = 2 * ((n : ℤ) + 1) ^ 3 := by ring
      have e3' : ((n : ℤ) + 1) * (((n : ℤ) + 1) ^ 2) = ((n : ℤ) + 1) ^ 3 := by ring
      rw [e3, abs_le] at hja; rw [e3', abs_le] at hjr
      obtain ⟨hja1, hja2⟩ := hja
      obtain ⟨hjr1, hjr2⟩ := hjr
      obtain ⟨hvb1, hvb2⟩ := hvb
      set c0 : ℤ := loc + v + j * a0 + ((W0 : ℤ) - j) * r0 with hc0
      refine Ends.setB ?_ (by simp; omega) ?_
      · simp [State.setv, Function.update_apply, h0, h4, h5, h6, h7, h12, tn2, hmb, hev, abs_le,
          -abs_mul]
        constructorm* _ ∧ _ <;> linarith
      refine Ends.setB ?_ (by simp; omega) ?_
      · have hsy' : (sy : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by exact_mod_cast hsy
        have hW2 := hW.p2
        simp [State.setv, Function.update_apply, h1, h12, abs_le]; constructor <;> linarith
      refine Ends.callGL (R := fun m _ => (∀ t ≤ Wc, m (row + t) = encM ((Z t ⊔ (Finset.range j).sup
          (fun t0 => (Finset.range (W1 + 1)).sup (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0))) ⊔
            (Finset.range (W1 + 1)).sup (termT1 c0 (sy + j) W1 a1 r1 F1 t))) ∧
          ∀ a, (a < row ∨ row + Wc < a) → m a = mem a)
        (T₁ := 70 * (W1 + 1) + 10)
        (vals := [c0, ((sy + j : ℕ) : ℤ), (row : ℤ), (Wc : ℤ), (base1 : ℤ), (W1 : ℤ), a1, r1])
        (by simp) ?_ hP1 hd (by simp; omega) ?_ ?_
      · simp [State.setv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
          h12, tn2, hmb, hev, hc0]
      · refine Ends.mono (T1_spec hP1 _ c0 (sy + j) row Wc base1 W1 a1 r1 F1
          (fun t => Z t ⊔ (Finset.range j).sup
            (fun t0 => (Finset.range (W1 + 1)).sup (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0)))
          hW ?_ ?_ hWc hW1 ha1 hr1 hrow hdis1 ?_ hF1b ?_) le_rfl ?_
        · rw [abs_le]; constructor <;> linarith
        · have : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
          omega
        · intro t1 ht1
          simp only [State.setv_mem]
          rw [hfr _ (Or.inl (by omega))]; exact hF1 t1 ht1
        · intro t ht; simp only [State.setv_mem]; exact hrw t ht
        · rintro σ' ⟨hA, hB⟩
          refine ⟨hA, fun a ha => ?_⟩
          rw [hB a ha]; exact hfr a ha
      · rintro σ'' hloc' ⟨hA, hB⟩
        have hinner : ∀ t, (Finset.range (W1 + 1)).sup (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t j) =
            (Finset.range (W1 + 1)).sup (termT1 c0 (sy + j) W1 a1 r1 F1 t) := by
          intro t; congr 1; funext t1; rw [termT0_coe loc sy W0 W1 a0 r0 a1 r1 F0 F1 t j t1 v hv]
        simp only [State.setv, Function.update_apply]
        simp [hloc' 0 (by decide), hloc' 1 (by decide), hloc' 2 (by decide), hloc' 3 (by decide),
          hloc' 4 (by decide), hloc' 5 (by decide), hloc' 6 (by decide), hloc' 7 (by decide),
          hloc' 8 (by decide), hloc' 9 (by decide), hloc' 10 (by decide), hloc' 11 (by decide),
          hloc' 12 (by decide), h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
        refine ⟨fun t ht => ?_, hB⟩
        rw [hA t ht, sup_range_succ' (fun t0 => (Finset.range (W1 + 1)).sup
          (termT0 loc sy W0 W1 a0 r0 a1 r1 F0 F1 t t0)) j]
        beta_reduce
        rw [hinner t, upd_comm]
  · have := Nat.mul_le_mul_left (W0 + 1) (show 1 ≤ W1 + 1 by omega)
    simp [forOv]; nlinarith
  · rintro σ ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrw, hfr⟩
    exact ⟨hrw, hfr⟩

end IntervalMaxCutEPTAS.Impl.F5
end


