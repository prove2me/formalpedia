-- Prove2me | solution 1 for DetSupportRank.DeterminantSupport.Supplement.claim_4_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-01T03:01:49.917287+00:00
-- url     : https://prove2.me/submissions/5c02952d-774d-44a6-917f-bdc0a3762360

import Definitions.hex_a0.hex_fc.Def_DetSupportRank_DeterminantSupport_Supplement_OrderedSubmatrices
import Definitions.hex_08.hex_73.Def_DetSupportRank_DeterminantSupport_Supplement_Pfaffian
import Definitions.hex_ff.hex_5b.Def_DetSupportRank_DeterminantSupport_Supplement_SpecialMatrices

noncomputable section
open scoped BigOperators
open Classical
namespace DetSupportRank.DeterminantSupport.Supplement

theorem c10_perm_id {m : ℕ} (hm : Even m) (f : Fin m → ℕ) (hf : StrictMono f)
    (σ : Equiv.Perm (Fin m)) (hσ : IsMatchingPermutation σ)
    (h : ∀ i : Fin m, i.val % 2 = 0 → ∀ hi : i.val + 1 < m,
      f (σ ⟨i.val + 1, hi⟩) = f (σ i) + 1) : σ = 1 := by
  suffices H : ∀ k, ∀ p : Fin m, p.val < 2 * k → σ p = p by
    refine Equiv.ext fun p => ?_
    simpa using H (p.val + 1) p (by omega)
  intro k
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
    intro p hp
    by_cases hpk : p.val < 2 * k
    · exact ih p hpk
    have hk : 2 * k < m := by omega
    have hk1 : 2 * k + 1 < m := by obtain ⟨r, hr⟩ := hm; omega
    have ha : σ ⟨2 * k, hk⟩ = ⟨2 * k, hk⟩ := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have hσj : σ (σ.symm ⟨2 * k, hk⟩) = ⟨2 * k, hk⟩ := by simp
        set j := σ.symm ⟨2 * k, hk⟩ with hj
        have hj_ge : 2 * k ≤ j.val := by
          by_contra hjl
          push Not at hjl
          have := ih j hjl
          rw [hσj] at this
          have := congrArg Fin.val this
          simp at this
          omega
        by_cases hjp : j.val % 2 = 0
        · by_cases hje : j.val = 2 * k
          · have : j = ⟨2 * k, hk⟩ := Fin.ext hje
            rw [this] at hσj
            rw [hσj] at hlt
            exact lt_irrefl _ hlt
          · have hlt2 : (⟨2 * k, hk⟩ : Fin m) < j := by
              rw [Fin.lt_def]; simp; omega
            have := hσ.2 ⟨2 * k, hk⟩ j (by simp) hjp hlt2
            rw [hσj] at this
            exact lt_irrefl _ (lt_trans hlt this)
        · have hj1 : j.val - 1 + 1 < m := by omega
          have h1 := hσ.1 ⟨j.val - 1, by omega⟩ (by simp; omega) hj1
          have hjj : (⟨j.val - 1 + 1, hj1⟩ : Fin m) = j := Fin.ext (by simp; omega)
          simp only [] at h1
          rw [hjj, hσj] at h1
          by_cases hj'a : j.val - 1 = 2 * k
          · have : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨2 * k, hk⟩ := Fin.ext hj'a
            rw [this] at h1
            exact lt_irrefl _ (lt_trans hlt h1)
          · have hlt2 : (⟨2 * k, hk⟩ : Fin m) < ⟨j.val - 1, by omega⟩ := by
              rw [Fin.lt_def]; simp; omega
            have := hσ.2 ⟨2 * k, hk⟩ ⟨j.val - 1, by omega⟩ (by simp) (by simp; omega) hlt2
            exact lt_irrefl _ (lt_trans hlt (lt_trans this h1))
      · by_contra hlt
        push Not at hlt
        have h2 := ih (σ ⟨2 * k, hk⟩) (by rw [Fin.lt_def] at hlt; simpa using hlt)
        have := σ.injective h2
        rw [this] at hlt
        exact lt_irrefl _ hlt
    have hb : σ ⟨2 * k + 1, hk1⟩ = ⟨2 * k + 1, hk1⟩ := by
      have h1 : σ ⟨2 * k, hk⟩ < σ ⟨2 * k + 1, hk1⟩ := hσ.1 ⟨2 * k, hk⟩ (by simp) hk1
      have h2 : f (σ ⟨2 * k + 1, hk1⟩) = f (σ ⟨2 * k, hk⟩) + 1 := h ⟨2 * k, hk⟩ (by simp) hk1
      rw [ha] at h1 h2
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have h3 := hf hlt
        have h4 := hf (show (⟨2 * k, hk⟩ : Fin m) < ⟨2 * k + 1, hk1⟩ by rw [Fin.lt_def]; simp)
        omega
      · rw [Fin.le_def]; rw [Fin.lt_def] at h1; simp at h1 ⊢; omega
    by_cases hpe : p.val = 2 * k
    · have : p = ⟨2 * k, hk⟩ := Fin.ext hpe
      rw [this]; exact ha
    · have : p = ⟨2 * k + 1, hk1⟩ := Fin.ext (by simp only; omega)
      rw [this]; exact hb

theorem c10_entry {F : Type*} [Field F] {n : ℕ} (x y : Fin n) (h : x < y) :
    sparseL F n x y = if x.val / 2 = y.val / 2 then 1 else 0 := by
  unfold sparseL denseK
  simp [h]

theorem c10_pf_gen {F : Type*} [Field F] {n m : ℕ} (hm : Even m) (e : Fin m → Fin n)
    (he : StrictMono e) :
    pfaffian (fun i j => sparseL F n (e i) (e j)) =
      if (∀ i : Fin m, i.val % 2 = 0 → ∀ hi : i.val + 1 < m,
        (e i).val % 2 = 0 ∧ (e ⟨i.val + 1, hi⟩).val = (e i).val + 1) then 1 else 0 := by
  unfold pfaffian
  rw [if_pos hm]
  have h1 : IsMatchingPermutation (1 : Equiv.Perm (Fin m)) := by
    refine ⟨fun i _ hi => ?_, fun i j _ _ h => h⟩
    simp [Fin.lt_def]
  rw [Finset.sum_eq_single_of_mem 1 (by simpa using h1)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id]
    split_ifs with hc
    · apply Finset.prod_eq_one
      intro i hi
      simp at hi
      have hi1 : i.val + 1 < m := by obtain ⟨r, hr⟩ := hm; omega
      rw [dif_pos hi1, c10_entry _ _ (he (show i < ⟨i.val + 1, hi1⟩ by rw [Fin.lt_def]; simp))]
      have := hc i hi hi1
      rw [if_pos (by omega)]
    · simp only [not_forall] at hc
      obtain ⟨i, hi0, hi1, hc⟩ := hc
      apply Finset.prod_eq_zero (i := i) (by simpa using hi0)
      have hlt := he (show i < ⟨i.val + 1, hi1⟩ by rw [Fin.lt_def]; simp)
      rw [dif_pos hi1, c10_entry _ _ hlt]
      rw [Fin.lt_def] at hlt
      rw [if_neg]
      intro h'
      exact hc ⟨by omega, by omega⟩
  · intro σ hσ hne
    simp at hσ
    apply mul_eq_zero_of_right
    by_contra hprod
    rw [← ne_eq, Finset.prod_ne_zero_iff] at hprod
    apply hne
    apply c10_perm_id hm (fun i => (e i).val) (fun a b hab => he hab) σ hσ
    intro i hi0 hi1
    have := hprod i (by simpa using hi0)
    beta_reduce at this
    have hlt := he (hσ.1 i hi0 hi1)
    rw [dif_pos hi1, c10_entry _ _ hlt] at this
    rw [Fin.lt_def] at hlt
    split_ifs at this with hh
    · omega
    · exact absurd rfl this

theorem c10_aligned_iff {n : ℕ} (hn : Even n) (J : Finset (Fin n)) :
    IsAligned J ↔ ∀ x ∈ J, ∀ y : Fin n, y.val / 2 = x.val / 2 → y ∈ J := by
  constructor
  · rintro ⟨B, rfl⟩ x hx y hy
    simp only [Finset.mem_biUnion, adjacentBlock, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    obtain ⟨b, hb, hxb⟩ := hx
    exact ⟨b, hb, by omega⟩
  · intro hC
    refine ⟨Finset.univ.filter (fun b : Fin (n / 2) => ∃ x ∈ J, x.val / 2 = b.val), ?_⟩
    ext x
    simp only [Finset.mem_biUnion, adjacentBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨⟨x.val / 2, by obtain ⟨r, hr⟩ := hn; omega⟩, ⟨x, hx, rfl⟩, ?_⟩
      dsimp only
      omega
    · rintro ⟨b, ⟨y, hy, hyb⟩, hxb⟩
      exact hC y hy x (by omega)

theorem c10_parity {n : ℕ} (J : Finset (Fin n))
    (hC : ∀ x ∈ J, ∀ y : Fin n, y.val / 2 = x.val / 2 → y ∈ J) :
    ∀ p : Fin J.card, ((J.orderEmbOfFin rfl) p).val % 2 = p.val % 2 := by
  set e := J.orderEmbOfFin rfl with he_def
  have hmem : ∀ y ∈ J, ∃ q, e q = y := fun y hy => by
    have : y ∈ Set.range e := by rw [he_def, Finset.range_orderEmbOfFin]; exact hy
    exact this
  have hlt : ∀ a b : Fin J.card, e a < e b ↔ a < b := fun a b => e.lt_iff_lt
  suffices H : ∀ k (p : Fin J.card), p.val = k → (e p).val % 2 = p.val % 2 from
    fun p => H _ p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p hpk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · by_contra hodd
    have hy : (⟨(e p).val - 1, by omega⟩ : Fin n) ∈ J :=
      hC (e p) (J.orderEmbOfFin_mem rfl p) _ (by dsimp only; omega)
    obtain ⟨q, hq⟩ := hmem _ hy
    have : e q < e p := by rw [hq, Fin.lt_def]; dsimp only; omega
    rw [hlt, Fin.lt_def] at this
    omega
  · have hp' : k - 1 < J.card := by omega
    have ih' := ih (k - 1) (by omega) ⟨k - 1, hp'⟩ rfl
    have hpp : e ⟨k - 1, hp'⟩ < e p := by rw [hlt, Fin.lt_def]; dsimp only; omega
    rw [Fin.lt_def] at hpp
    dsimp only at ih'
    by_cases hpar : (k - 1) % 2 = 0
    · have hy : (⟨(e ⟨k - 1, hp'⟩).val + 1, by omega⟩ : Fin n) ∈ J :=
        hC (e ⟨k - 1, hp'⟩) (J.orderEmbOfFin_mem rfl _) _ (by dsimp only; omega)
      obtain ⟨q, hq⟩ := hmem _ hy
      have h1 : e ⟨k - 1, hp'⟩ < e q := by rw [hq, Fin.lt_def]; dsimp only; omega
      rw [hlt, Fin.lt_def] at h1
      dsimp only at h1
      have h2 : e p ≤ e q := by rw [e.le_iff_le, Fin.le_def]; omega
      rw [hq, Fin.le_def] at h2
      dsimp only at h2
      omega
    · by_contra hodd
      have hy : (⟨(e p).val - 1, by omega⟩ : Fin n) ∈ J :=
        hC (e p) (J.orderEmbOfFin_mem rfl p) _ (by dsimp only; omega)
      obtain ⟨q, hq⟩ := hmem _ hy
      have h1 : e ⟨k - 1, hp'⟩ < e q := by rw [hq, Fin.lt_def]; dsimp only; omega
      have h2 : e q < e p := by rw [hq, Fin.lt_def]; dsimp only; omega
      rw [hlt, Fin.lt_def] at h1 h2
      dsimp only at h1
      omega

theorem c10_next {n : ℕ} (J : Finset (Fin n))
    (hC : ∀ x ∈ J, ∀ y : Fin n, y.val / 2 = x.val / 2 → y ∈ J) :
    ∀ i : Fin J.card, i.val % 2 = 0 → ∀ hi : i.val + 1 < J.card,
      ((J.orderEmbOfFin rfl) i).val % 2 = 0 ∧
        ((J.orderEmbOfFin rfl) ⟨i.val + 1, hi⟩).val = ((J.orderEmbOfFin rfl) i).val + 1 := by
  intro i hi0 hi1
  have hpar := c10_parity J hC i
  set e := J.orderEmbOfFin rfl with he_def
  have hmem : ∀ y ∈ J, ∃ q, e q = y := fun y hy => by
    have : y ∈ Set.range e := by rw [he_def, Finset.range_orderEmbOfFin]; exact hy
    exact this
  have hii : e i < e ⟨i.val + 1, hi1⟩ := by rw [e.lt_iff_lt, Fin.lt_def]; dsimp only; omega
  rw [Fin.lt_def] at hii
  have hy : (⟨(e i).val + 1, by omega⟩ : Fin n) ∈ J :=
    hC (e i) (J.orderEmbOfFin_mem rfl _) _ (by dsimp only; omega)
  obtain ⟨q, hq⟩ := hmem _ hy
  have h1 : e i < e q := by rw [hq, Fin.lt_def]; dsimp only; omega
  rw [e.lt_iff_lt, Fin.lt_def] at h1
  have h2 : e ⟨i.val + 1, hi1⟩ ≤ e q := by rw [e.le_iff_le, Fin.le_def]; dsimp only; omega
  rw [hq, Fin.le_def] at h2
  dsimp only at h2
  exact ⟨by omega, by omega⟩

theorem c10_odd {n : ℕ} (hn : Even n) (J : Finset (Fin n))
    (hC : ∀ x ∈ J, ∀ y : Fin n, y.val / 2 = x.val / 2 → y ∈ J) (hm : ¬ Even J.card) : False := by
  have hm2 : J.card % 2 = 1 := by rw [Nat.not_even_iff] at hm; exact hm
  have hp : J.card - 1 < J.card := by omega
  have hpar := c10_parity J hC ⟨J.card - 1, hp⟩
  set e := J.orderEmbOfFin rfl with he_def
  have hmem : ∀ y ∈ J, ∃ q, e q = y := fun y hy => by
    have : y ∈ Set.range e := by rw [he_def, Finset.range_orderEmbOfFin]; exact hy
    exact this
  dsimp only at hpar
  have hlt := (e ⟨J.card - 1, hp⟩).isLt
  have hy : (⟨(e ⟨J.card - 1, hp⟩).val + 1, by obtain ⟨r, hr⟩ := hn; omega⟩ : Fin n) ∈ J :=
    hC (e ⟨J.card - 1, hp⟩) (J.orderEmbOfFin_mem rfl _) _ (by dsimp only; omega)
  obtain ⟨q, hq⟩ := hmem _ hy
  have h1 : e ⟨J.card - 1, hp⟩ < e q := by rw [hq, Fin.lt_def]; dsimp only; omega
  rw [e.lt_iff_lt, Fin.lt_def] at h1
  dsimp only at h1
  have := q.isLt
  omega

theorem c10_closure_of {n : ℕ} (J : Finset (Fin n)) (hm : Even J.card)
    (hc : ∀ i : Fin J.card, i.val % 2 = 0 → ∀ hi : i.val + 1 < J.card,
      ((J.orderEmbOfFin rfl) i).val % 2 = 0 ∧
        ((J.orderEmbOfFin rfl) ⟨i.val + 1, hi⟩).val = ((J.orderEmbOfFin rfl) i).val + 1) :
    ∀ x ∈ J, ∀ y : Fin n, y.val / 2 = x.val / 2 → y ∈ J := by
  set e := J.orderEmbOfFin rfl with he_def
  have hmem : ∀ y ∈ J, ∃ q, e q = y := fun y hy => by
    have : y ∈ Set.range e := by rw [he_def, Finset.range_orderEmbOfFin]; exact hy
    exact this
  intro x hx y hy
  obtain ⟨p, rfl⟩ := hmem x hx
  by_cases hp : p.val % 2 = 0
  · have hp1 : p.val + 1 < J.card := by obtain ⟨r, hr⟩ := hm; omega
    obtain ⟨h1, h2⟩ := hc p hp hp1
    have : y.val = (e p).val ∨ y.val = (e ⟨p.val + 1, hp1⟩).val := by omega
    rcases this with h | h
    · rw [Fin.ext h]; exact J.orderEmbOfFin_mem rfl _
    · rw [Fin.ext h]; exact J.orderEmbOfFin_mem rfl _
  · have hp0 : p.val - 1 + 1 < J.card := by omega
    obtain ⟨h1, h2⟩ := hc ⟨p.val - 1, by omega⟩ (by dsimp only; omega) hp0
    have hpe : (⟨p.val - 1 + 1, hp0⟩ : Fin J.card) = p := Fin.ext (by dsimp only; omega)
    rw [hpe] at h2
    have : y.val = (e ⟨p.val - 1, by omega⟩).val ∨ y.val = (e p).val := by omega
    rcases this with h | h
    · rw [Fin.ext h]; exact J.orderEmbOfFin_mem rfl _
    · rw [Fin.ext h]; exact J.orderEmbOfFin_mem rfl _

end DetSupportRank.DeterminantSupport.Supplement

open DetSupportRank.DeterminantSupport.Supplement in
theorem solution {F : Type*} [Field F] (n : ℕ) (he : Even n) :
    pfaffian (sparseL F n) = 1 ∧
      ∀ J : Finset (Fin n),
        pfaffian (orderedSubmatrix (sparseL F n) J J) =
          if IsAligned J then 1 else 0 := by
  constructor
  · have h := c10_pf_gen (F := F) he (id : Fin n → Fin n) strictMono_id
    rw [if_pos (fun i hi0 hi1 => ⟨hi0, rfl⟩)] at h
    exact h
  · intro J
    by_cases hm : Even J.card
    · have h := c10_pf_gen (F := F) hm (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl).strictMono
      unfold orderedSubmatrix
      change pfaffian (fun i j => sparseL F n (J.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)) = _
      rw [h]
      by_cases ha : IsAligned J
      · rw [if_pos ha, if_pos (c10_next J ((c10_aligned_iff he J).1 ha))]
      · rw [if_neg ha, if_neg]
        intro hc
        exact ha ((c10_aligned_iff he J).2 (c10_closure_of J hm hc))
    · unfold pfaffian
      rw [if_neg hm, if_neg]
      intro ha
      exact c10_odd he J ((c10_aligned_iff he J).1 ha) hm
