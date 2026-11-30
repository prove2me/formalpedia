-- Prove2me | Definitions.hex_ce.hex_9f.Def_IMCEPTAS_ReconM
-- name    : IMCEPTAS_ReconM
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:29.284657+00:00
-- url     : https://prove2.me/theorems/ce9f2849-30df-4acf-8d3d-7a5b0595f8a9
-- title:
--   EPTAS for interval Max-Cut: reconstruction 0 (digits and existence)
-- statement:
--   Reconstruction for the program of Theorem 1.1, preliminaries: the digits of the allowed counts $D_g$, the congruence of table entries when boundary vectors agree on the recent groups, bounds on entries, and the existence of a vector of own-group counts attaining every finite entry (from the table recurrence, Lemma 5.2).
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface
import Definitions.hex_e4.hex_50.Def_IMCEPTAS_Cells
import Theorems.hex_5f.hex_4b.Thm_IntervalMaxCutEPTAS_Scheme_lemma_5_2

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Classical

variable {n : ℕ}

theorem gsize_le (S : Setup n) (g : Fin n) : gsize S g ≤ n := by
  unfold gsize; exact (Finset.card_le_univ _).trans (by simp)

theorem W_le (S : Setup n) (C : ℕ) : W S C ≤ n := by
  unfold W; exact (Finset.card_le_univ _).trans (by simp)

theorem delta_pos (S : Setup n) (γ : ℝ) (g : Fin n) : 1 ≤ delta S γ g := by
  unfold delta; exact le_max_left _ _

theorem mem_Dset_le (S : Setup n) (γ : ℝ) (g : Fin n) (x : ℕ) (h : x ∈ Dset S γ g) :
    x ≤ gsize S g := by
  unfold Dset at h
  rcases Finset.mem_insert.1 h with h1 | h1
  · omega
  · have := (Finset.mem_filter.1 h1).1; simp at this; omega

theorem zero_mem_Dset (S : Setup n) (γ : ℝ) (g : Fin n) : 0 ∈ Dset S γ g := by
  unfold Dset; apply Finset.mem_insert_of_mem; simp

theorem gsize_mem_Dset (S : Setup n) (γ : ℝ) (g : Fin n) : gsize S g ∈ Dset S γ g := by
  unfold Dset; exact Finset.mem_insert_self _ _

theorem filter_dvd_eq (s δ : ℕ) (hδ : 1 ≤ δ) :
    (Finset.range (s + 1)).filter (fun x => δ ∣ x) = (Finset.range (s / δ + 1)).image (· * δ) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, c, rfl⟩
    refine ⟨c, ?_, by ring⟩
    have : c ≤ s / δ := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    omega
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, Dvd.intro_left c rfl⟩
    have h1 : c * δ ≤ s / δ * δ := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.div_mul_le_self s δ
    omega

theorem Dset_card (S : Setup n) (γ : ℝ) (g : Fin n) :
    (Dset S γ g).card = gsize S g / delta S γ g + 1 +
      (if delta S γ g ∣ gsize S g then 0 else 1) := by
  have hδ := delta_pos S γ g
  unfold Dset
  rw [filter_dvd_eq _ _ hδ]
  have hinj : Function.Injective (· * delta S γ g) := fun a b h => by
    simpa [Nat.mul_right_cancel_iff (by omega : 0 < delta S γ g)] using h
  split_ifs with hd
  · have : gsize S g ∈ (Finset.range (gsize S g / delta S γ g + 1)).image (· * delta S γ g) := by
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨gsize S g / delta S γ g, by omega, Nat.div_mul_cancel hd⟩
    rw [Finset.insert_eq_of_mem this, Finset.card_image_of_injective _ hinj]; simp
  · have : gsize S g ∉ (Finset.range (gsize S g / delta S γ g + 1)).image (· * delta S γ g) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro c _ hc; exact hd ⟨c, by rw [← hc]; ring⟩
    rw [Finset.card_insert_of_notMem this, Finset.card_image_of_injective _ hinj]; simp

theorem Dset_card_pos (S : Setup n) (γ : ℝ) (g : Fin n) : 1 ≤ (Dset S γ g).card :=
  Finset.card_pos.2 ⟨_, gsize_mem_Dset S γ g⟩

theorem dval_spec (S : Setup n) (γ : ℝ) (g : Fin n) (d : ℕ) (hd : d < (Dset S γ g).card) :
    dval S γ g d ∈ Dset S γ g ∧ ddig S γ g (dval S γ g d) = d := by
  have hc := Dset_card S γ g
  have hδ := delta_pos S γ g
  set s := gsize S g with hs
  set δ := delta S γ g with hδdef
  have hq := Nat.div_add_mod s δ
  have hr := Nat.mod_lt s (by omega : 0 < δ)
  unfold dval ddig
  rw [← hs, ← hδdef]
  by_cases hle : d * δ ≤ s
  · rw [min_eq_left hle]
    refine ⟨?_, ?_⟩
    · unfold Dset; apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Dvd.intro_left d rfl⟩
    · split_ifs with h1
      ·
        have hdv : δ ∣ s := ⟨d, by rw [← h1]; ring⟩
        rw [if_pos hdv] at hc
        have : d = s / δ := by rw [← h1]; exact (Nat.mul_div_cancel _ (by omega)).symm
        omega
      · exact Nat.mul_div_cancel _ (by omega)
  · push Not at hle
    rw [min_eq_right hle.le]
    refine ⟨gsize_mem_Dset S γ g, ?_⟩
    rw [if_pos rfl]
    have h1 : s / δ < d := by
      by_contra h; push Not at h
      have : d * δ ≤ s / δ * δ := Nat.mul_le_mul_right _ h
      have := Nat.div_mul_le_self s δ; omega
    split_ifs at hc with hdv
    · omega
    · omega

theorem dval_ddig (S : Setup n) (γ : ℝ) (g : Fin n) (x : ℕ) (hx : x ∈ Dset S γ g) :
    dval S γ g (ddig S γ g x) = x := by
  have hc := Dset_card S γ g
  have hδ := delta_pos S γ g
  have hxs := mem_Dset_le S γ g x hx
  unfold dval ddig
  split_ifs with h1
  · rw [h1]
    apply min_eq_right
    split_ifs at hc with hdv
    · rw [hc]; simp [Nat.div_mul_cancel hdv]
    · rw [hc]; simp
      have := Nat.lt_div_mul_add (a := gsize S g) (by omega : 0 < delta S γ g)
      nlinarith
  · have hdv : delta S γ g ∣ x := by
      unfold Dset at hx
      rcases Finset.mem_insert.1 hx with h2 | h2
      · exact absurd h2 h1
      · exact (Finset.mem_filter.1 h2).2
    rw [Nat.div_mul_cancel hdv]; exact min_eq_left hxs

theorem ddig_lt_card (S : Setup n) (γ : ℝ) (g : Fin n) (x : ℕ) (hx : x ∈ Dset S γ g) :
    ddig S γ g x < (Dset S γ g).card := by
  have hc := Dset_card S γ g
  have hδ := delta_pos S γ g
  have hxs := mem_Dset_le S γ g x hx
  unfold ddig
  split_ifs with h1
  · have := Dset_card_pos S γ g; omega
  · have : x / delta S γ g ≤ gsize S g / delta S γ g := Nat.div_le_div_right hxs
    split_ifs at hc <;> omega

theorem dval_le (S : Setup n) (γ : ℝ) (g : Fin n) (d : ℕ) : dval S γ g d ≤ gsize S g := by
  unfold dval; exact min_le_right _ _

theorem mem_groupOf_self (S : Setup n) (g : Fin n) (h : ¬ Rejected S g) : g ∈ groupOf S g := by
  unfold groupOf; simp [h]

theorem groups_iff (S : Setup n) (g : Fin n) : g ∈ groups S ↔ ¬ Rejected S g ∧ rep S g = g := by
  unfold groups IsGroupRep rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, hmin⟩
    have hne : (groupOf S g).Nonempty := ⟨g, mem_groupOf_self S g hr⟩
    refine ⟨hr, ?_⟩
    rw [dif_pos hne]
    exact le_antisymm (Finset.min'_le _ _ (mem_groupOf_self S g hr))
      (Finset.le_min' _ _ _ hmin)
  · rintro ⟨hr, he⟩
    have hne : (groupOf S g).Nonempty := ⟨g, mem_groupOf_self S g hr⟩
    rw [dif_pos hne] at he
    refine ⟨hr, fun u hu => ?_⟩
    rw [← he]; exact Finset.min'_le _ _ hu

theorem groups_retained (S : Setup n) (g : Fin n) (h : g ∈ groups S) : ¬ Rejected S g :=
  ((groups_iff S g).1 h).1

theorem propAnc_le (A C : ℕ) (h : IsProperAncestor A C) : A ≤ C / 2 := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ _

theorem recent_groups (S : Setup n) (C : ℕ) (g : Fin n) (h : g ∈ recent S C) : g ∈ groups S :=
  (Finset.mem_filter.1 h).1

theorem recent_anchor (S : Setup n) (C : ℕ) (g : Fin n) (h : g ∈ recent S C) :
    anchor S g ≤ C / 2 :=
  propAnc_le _ _ (Finset.mem_filter.1 h).2.1

theorem old_groups (S : Setup n) (C : ℕ) (g : Fin n) (h : g ∈ old S C) : g ∈ groups S :=
  (Finset.mem_filter.1 h).1

theorem old_anchor (S : Setup n) (C : ℕ) (g : Fin n) (h : g ∈ old S C) :
    anchor S g ≤ C / 2 :=
  propAnc_le _ _ (Finset.mem_filter.1 h).2.1

theorem own_groups (S : Setup n) (C : ℕ) (g : Fin n) (h : g ∈ own S C) : g ∈ groups S :=
  (Finset.mem_filter.1 h).1

theorem own_anchor (S : Setup n) (C : ℕ) (g : Fin n) (h : g ∈ own S C) : anchor S g = C :=
  (Finset.mem_filter.1 h).2

theorem recent_not_own (S : Setup n) (C : ℕ) (hC : 1 ≤ C) (g : Fin n) (h : g ∈ recent S C) :
    g ∉ own S C := by
  intro h'
  have h1 := recent_anchor S C g h
  have h2 := own_anchor S C g h'
  omega

theorem old_child_not_own (S : Setup n) (hb : 1 ≤ S.b) (C C' : ℕ) (hC : 1 ≤ C)
    (hC' : C' = 2 * C ∨ C' = 2 * C + 1) (g : Fin n) (h : g ∈ old S C') : g ∉ own S C := by
  intro h'
  have h2 := own_anchor S C g h'
  have h1 := (Finset.mem_filter.1 h).2.2.1
  unfold age at h1
  rw [h2] at h1
  have : cellDepth C' = cellDepth C + 1 := by
    rcases hC' with rfl | rfl
    · exact F3.cellDepth_two_mul C hC
    · exact F3.cellDepth_two_mul_add_one C hC
  omega

theorem val_congr (S : Setup n) (C : ℕ) (T : Finset (Fin n)) (x x' : Fin n → ℕ)
    (h : ∀ g ∈ recent S C, x g = x' g) : val S C T x = val S C T x' := by
  unfold val
  congr 1
  exact Finset.sum_congr rfl fun g hg => by rw [h g hg]

theorem F_congr (S : Setup n) (γ : ℝ) (C : ℕ) (x x' : Fin n → ℕ) (t : ℕ)
    (h : ∀ g ∈ recent S C, x g = x' g) : F S γ C x t = F S γ C x' t := by
  unfold F
  congr 1
  exact Finset.image_congr fun T _ => val_congr S C T x x' h

theorem Loc_congr (S : Setup n) (C : ℕ) (x x' y y' : Fin n → ℕ)
    (hx : ∀ g ∈ recent S C, x g = x' g) (hy : ∀ g ∈ own S C, y g = y' g) :
    Loc S C x y = Loc S C x' y' := by
  unfold Loc
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun g hg => by rw [hy g hg]
  · exact Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun g' hg' => by
      rw [hy g hg, hy g' (Finset.mem_filter.1 hg').1]
  · exact Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun g' hg' => by
      rw [hy g hg, hx g' (Finset.mem_filter.1 hg').1]

theorem ysize_congr (S : Setup n) (C : ℕ) (y y' : Fin n → ℕ) (hy : ∀ g ∈ own S C, y g = y' g) :
    ysize S C y = ysize S C y' := by
  unfold ysize; exact Finset.sum_congr rfl fun g hg => hy g hg

theorem dR_congr (S : Setup n) (C C' : ℕ) (x x' : Fin n → ℕ)
    (h : ∀ g ∈ old S C', x g = x' g) : dR S C C' x = dR S C C' x' := by
  unfold dR
  exact Finset.sum_congr rfl fun g hg => by rw [h g (Finset.mem_sdiff.1 hg).1]

@[simp] theorem xChild_self (S : Setup n) (C : ℕ) (w : Fin n → ℕ) : xChild S C w w = w := by
  funext g; unfold xChild; split_ifs <;> rfl

def AgreeLe (S : Setup n) (C : ℕ) (w w' : Fin n → ℕ) : Prop :=
  ∀ g ∈ groups S, anchor S g ≤ C → w g = w' g

theorem AgreeLe.mono {S : Setup n} {C C' : ℕ} {w w' : Fin n → ℕ} (h : AgreeLe S C w w')
    (hC : C' ≤ C) : AgreeLe S C' w w' := fun g hg ha => h g hg (by omega)

theorem F_agree (S : Setup n) (γ : ℝ) (C : ℕ) (w w' : Fin n → ℕ) (t : ℕ)
    (h : AgreeLe S (C / 2) w w') : F S γ C w t = F S γ C w' t :=
  F_congr S γ C w w' t fun g hg => h g (recent_groups S C g hg) (recent_anchor S C g hg)

theorem childTerm_agree (S : Setup n) (γ : ℝ) (C C' : ℕ) (w w' : Fin n → ℕ) (t : ℕ)
    (h : AgreeLe S (C' / 2) w w') : childTerm S γ C C' w w t = childTerm S γ C C' w' w' t := by
  unfold childTerm
  rw [xChild_self, xChild_self, F_agree S γ C' w w' t h,
    dR_congr S C C' w w' fun g hg => h g (old_groups S C' g hg) (old_anchor S C' g hg)]

theorem Loc_agree (S : Setup n) (C : ℕ) (w w' : Fin n → ℕ) (h : AgreeLe S C w w') :
    Loc S C w w = Loc S C w' w' :=
  Loc_congr S C w w' w w'
    (fun g hg => h g (recent_groups S C g hg) (le_trans (recent_anchor S C g hg) (Nat.div_le_self _ _)))
    (fun g hg => h g (own_groups S C g hg) (own_anchor S C g hg).le)

theorem ysize_agree (S : Setup n) (C : ℕ) (w w' : Fin n → ℕ) (h : AgreeLe S C w w') :
    ysize S C w = ysize S C w' :=
  ysize_congr S C w w' fun g hg => h g (own_groups S C g hg) (own_anchor S C g hg).le

theorem sum_bound (s : Finset (Fin n)) (f : Fin n → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ B) : 0 ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ n * B := by
  refine ⟨Finset.sum_nonneg fun i hi => (h i hi).1, ?_⟩
  have h1 := Finset.sum_le_card_nsmul s f B fun i hi => (h i hi).2
  have h2 : (s.card : ℤ) ≤ n := by exact_mod_cast (Finset.card_le_univ s).trans (by simp)
  simp at h1
  nlinarith

theorem val_bound (S : Setup n) (C : ℕ) (T : Finset (Fin n)) (x : Fin n → ℕ)
    (hx : ∀ g ∈ recent S C, x g ≤ gsize S g) :
    0 ≤ val S C T x ∧ val S C T x ≤ (n : ℤ) ^ 2 + (n : ℤ) ^ 3 := by
  unfold val
  have hc : ((((T ×ˢ (VC S C \ T)).filter (fun p => (H S).Adj p.1 p.2)).card : ℕ) : ℤ) ≤ n ^ 2 := by
    have : ((T ×ˢ (VC S C \ T)).filter (fun p => (H S).Adj p.1 p.2)).card ≤ n ^ 2 :=
      (Finset.card_le_univ _).trans (by simp [sq])
    exact_mod_cast this
  have hs := sum_bound (recent S C) (fun g => ∑ v ∈ (VC S C).filter (fun v => (H S).Adj v g),
      (if v ∈ T then (gsize S g : ℤ) - (x g : ℤ) else (x g : ℤ))) ((n : ℤ) * n) (by positivity)
    (fun g hg => by
      have hg1 := hx g hg
      have hg2 := gsize_le S g
      have := sum_bound ((VC S C).filter (fun v => (H S).Adj v g))
        (fun v => (if v ∈ T then (gsize S g : ℤ) - (x g : ℤ) else (x g : ℤ))) (n : ℤ)
        (by positivity) (fun v _ => by
          have e1 : (x g : ℤ) ≤ gsize S g := by exact_mod_cast hg1
          have e2 : (gsize S g : ℤ) ≤ n := by exact_mod_cast hg2
          split_ifs <;> constructor <;> linarith [(Nat.cast_nonneg (x g) : (0:ℤ) ≤ x g)])
      exact this)
  constructor
  · have := hs.1; positivity
  · nlinarith [hs.2]

theorem F_fin (S : Setup n) (γ : ℝ) (C : ℕ) (x : Fin n → ℕ) (t : ℕ) (hx : IsBoundary S γ C x)
    (h : F S γ C x t ≠ ⊥) :
    ∃ z : ℕ, F S γ C x t = ((z : ℤ) : WithBot ℤ) ∧ (z : ℤ) ≤ (n : ℤ) ^ 2 + (n : ℤ) ^ 3 := by
  unfold F at h ⊢
  set s := (Finset.univ.powerset.filter (fun T => T ⊆ VC S C ∧ Allowed S γ T ∧ T.card = t)).image
    (fun T => val S C T x)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h
  have hmem : a ∈ s := Finset.mem_of_max ha.symm
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hmem
  have hb := val_bound S C T x fun g hg => mem_Dset_le S γ g _ (hx g hg)
  refine ⟨(val S C T x).toNat, ?_, ?_⟩
  · rw [← ha, Int.toNat_of_nonneg hb.1]
  · rw [Int.toNat_of_nonneg hb.1]; exact hb.2

theorem enc_coe (z : ℤ) : enc (z : WithBot ℤ) = z := rfl

theorem enc_bot : enc (⊥ : WithBot ℤ) = -1 := rfl

theorem enc_nonneg_ne_bot (a : WithBot ℤ) (h : 0 ≤ enc a) : a ≠ ⊥ ∧ a = ((enc a : ℤ) : WithBot ℤ) := by
  induction a with
  | bot => simp [enc_bot] at h
  | coe z => exact ⟨WithBot.coe_ne_bot, rfl⟩

theorem Loc_bound (S : Setup n) (C : ℕ) (w : Fin n → ℕ)
    (hw : ∀ g ∈ own S C ∪ recent S C, w g ≤ gsize S g) :
    0 ≤ Loc S C w w ∧ Loc S C w w ≤ 5 * ((n : ℤ) + 1) ^ 4 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hw' : ∀ g ∈ own S C ∪ recent S C, (0 : ℤ) ≤ w g ∧ (w g : ℤ) ≤ gsize S g ∧
      (gsize S g : ℤ) ≤ n := fun g hg =>
    ⟨by positivity, by exact_mod_cast hw g hg, by exact_mod_cast gsize_le S g⟩
  have ho : ∀ g ∈ own S C, g ∈ own S C ∪ recent S C := fun g hg => Finset.mem_union_left _ hg
  have hr : ∀ g ∈ recent S C, g ∈ own S C ∪ recent S C := fun g hg => Finset.mem_union_right _ hg
  have h1 := sum_bound (own S C) (fun g => (w g : ℤ) * ((gsize S g : ℤ) - w g)) ((n : ℤ) * n)
    (by positivity) (fun g hg => by
      obtain ⟨a1, a2, a3⟩ := hw' g (ho g hg)
      constructor <;> nlinarith)
  have h2 := sum_bound (own S C) (fun g => ∑ g' ∈ (own S C).filter (fun g' => g < g' ∧ GAdj S g g'),
      ((w g : ℤ) * ((gsize S g' : ℤ) - w g') + ((gsize S g : ℤ) - w g) * w g'))
    ((n : ℤ) * (2 * n * n)) (by positivity) (fun g hg => by
      obtain ⟨a1, a2, a3⟩ := hw' g (ho g hg)
      exact sum_bound _ _ _ (by positivity) fun g' hg' => by
        obtain ⟨b1, b2, b3⟩ := hw' g' (ho g' (Finset.mem_filter.1 hg').1)
        constructor <;> nlinarith)
  have h3 := sum_bound (own S C) (fun g => ∑ g' ∈ (recent S C).filter (fun g' => GAdj S g g'),
      ((w g : ℤ) * ((gsize S g' : ℤ) - w g') + ((gsize S g : ℤ) - w g) * w g'))
    ((n : ℤ) * (2 * n * n)) (by positivity) (fun g hg => by
      obtain ⟨a1, a2, a3⟩ := hw' g (ho g hg)
      exact sum_bound _ _ _ (by positivity) fun g' hg' => by
        obtain ⟨b1, b2, b3⟩ := hw' g' (hr g' (Finset.mem_filter.1 hg').1)
        constructor <;> nlinarith)
  unfold Loc
  constructor
  · linarith [h1.1, h2.1, h3.1]
  · nlinarith [h1.2, h2.2, h3.2]

theorem sum_sort (s : Finset (Fin n)) (f : Fin n → ℤ) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ g ∈ s, f g := by
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem mem_sort' (s : Finset (Fin n)) (g : Fin n) : g ∈ s.sort (· ≤ ·) ↔ g ∈ s :=
  Finset.mem_sort _

theorem leaf_iff (C : ℕ) (hC : IsCell n C) : IsLeaf n C ↔ 4 * bigM n ≤ C := by
  unfold IsLeaf
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have := F3.cellLen_two_mul n C hC.1 h'
    have := F3.cellLen_pos n (2 * C) (by omega) (by omega)
    omega
  · intro h; exact F3.cellLen_leaf n C h hC.2

def GoodN (S : Setup n) (γ : ℝ) (C : ℕ) (w : Fin n → ℕ) (z : ℤ) (t t0 t1 : ℕ) : Prop :=
  t0 ≤ W S (2 * C) ∧ t1 ≤ W S (2 * C + 1) ∧ ysize S C w + t0 + t1 = t ∧
  F S γ (2 * C) w t0 ≠ ⊥ ∧ F S γ (2 * C + 1) w t1 ≠ ⊥ ∧
  ((z : ℤ) : WithBot ℤ) = ((Loc S C w w : ℤ) : WithBot ℤ) + childTerm S γ C (2 * C) w w t0 +
    childTerm S γ C (2 * C + 1) w w t1

def Good (S : Setup n) (γ : ℝ) (C : ℕ) (w : Fin n → ℕ) (z : ℤ) (t : ℕ) : Prop :=
  if IsLeaf n C then ysize S C w = t ∧ Loc S C w w = z else ∃ t0 t1, GoodN S γ C w z t t0 t1

theorem sup_ne_bot_exists {α : Type} (s : Finset α) (f : α → WithBot ℤ) (z : ℤ)
    (h : s.sup f = (z : WithBot ℤ)) : ∃ a ∈ s, f a = (z : WithBot ℤ) := by
  have hne : s.Nonempty := by
    by_contra h'
    rw [Finset.not_nonempty_iff_eq_empty] at h'
    rw [h', Finset.sup_empty] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup s hne f
  exact ⟨a, ha, he ▸ h⟩

theorem good_exists (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (C : ℕ) (hC : IsCell n C) (w : Fin n → ℕ) (hw : IsBoundary S γ C w) (t : ℕ)
    (ht : t ≤ W S C) (z : ℤ) (hz : F S γ C w t = (z : WithBot ℤ)) :
    ∃ w' : Fin n → ℕ, (∀ g, g ∉ own S C → w' g = w g) ∧ (∀ g ∈ own S C, w' g ∈ Dset S γ g) ∧
      Good S γ C w' z t := by
  have h52 := lemma_5_2 S hb hθ γ hγ0 hγ1 C hC w hw t ht
  rw [hz] at h52
  have hro : ∀ g ∈ recent S C, g ∉ own S C := recent_not_own S C hC.1
  unfold Good
  by_cases hl : IsLeaf n C
  · simp only [if_pos hl] at h52 ⊢
    obtain ⟨y, hy, he⟩ := sup_ne_bot_exists _ _ _ h52.symm
    split_ifs at he with hc
    · refine ⟨fun g => if g ∈ own S C then y g else w g, fun g hg => by simp [hg], fun g hg => ?_, ?_, ?_⟩
      · have := Fintype.mem_piFinset.1 hy g; simp [hg] at this ⊢; exact this
      · rw [← hc]; exact ysize_congr S C _ _ fun g hg => by simp [hg]
      · have he' : Loc S C w y = z := by exact_mod_cast he
        rw [← he']
        exact Loc_congr S C _ _ _ _ (fun g hg => by simp [hro g hg]) (fun g hg => by simp [hg])
    · exact absurd he WithBot.bot_ne_coe
  · simp only [if_neg hl] at h52 ⊢
    obtain ⟨⟨y, t0, t1⟩, hy, he⟩ := sup_ne_bot_exists _ _ _ h52.symm
    simp only [Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨hy, ht0, ht1⟩ := hy
    split_ifs at he with hc
    · dsimp only at hc he
      set w' : Fin n → ℕ := fun g => if g ∈ own S C then y g else w g with hw'
      have hx : xChild S C w y = w' := rfl
      have hct : ∀ C', (C' = 2 * C ∨ C' = 2 * C + 1) → ∀ t',
          childTerm S γ C C' w y t' = childTerm S γ C C' w' w' t' := by
        intro C' hC' t'
        unfold childTerm
        rw [hx, xChild_self, dR_congr S C C' w w' fun g hg => by
          simp [old_child_not_own S (by omega) C C' hC.1 hC' g hg, hw']]
      have hL : Loc S C w y = Loc S C w' w' :=
        Loc_congr S C _ _ _ _ (fun g hg => by simp [hw', hro g hg]) (fun g hg => by simp [hw', hg])
      rw [hct _ (Or.inl rfl), hct _ (Or.inr rfl), hL] at he
      have hys : ysize S C y = ysize S C w' := ysize_congr S C _ _ fun g hg => by simp [hw', hg]
      refine ⟨w', fun g hg => by simp [hw', hg], fun g hg => ?_, t0, t1, by omega, by omega,
        by omega, ?_, ?_, he.symm⟩
      · have := Fintype.mem_piFinset.1 hy g; simp [hw', hg] at this ⊢; exact this
      · intro hbot
        simp [childTerm, hbot] at he
      · intro hbot
        simp [childTerm, hbot] at he
    · exact absurd he WithBot.bot_ne_coe

end IntervalMaxCutEPTAS.Impl.F6
end


