-- Prove2me | solution 1 for Prove2MePermutationDigraphGP.strict_improvement
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T20:45:51.326725+00:00
-- url     : https://prove2.me/submissions/21807974-a0c0-4a69-9319-4e0d149bf069

import Definitions.hex_c9.hex_de.Def_Prove2MePermutationDigraphGP
import Mathlib

namespace PDGSol

open Prove2MePermutationDigraphGP Finset

variable {k N : ℕ}

/-- Words whose last symbol is a marker (`< 3`) and whose other symbols are not. -/
noncomputable def Sel (k N : ℕ) : Finset (Fin k ↪ Fin N) :=
  univ.filter (fun u => ∀ i : Fin k, (i.val + 1 = k → (u i).val < 3) ∧ (i.val + 1 < k → 3 ≤ (u i).val))

theorem shift {u : Fin k ↪ Fin N} {ℓ : ℕ} (x : Fin (ℓ + 1) → (Fin k ↪ Fin N)) (h0 : x 0 = u)
    (hstep : ∀ i : Fin ℓ, Arc k N (x i.castSucc) (x i.succ)) :
    ∀ j (hj : j ≤ ℓ) (t : Fin k) (ht : t.val + j < k), x ⟨j, by omega⟩ t = u ⟨t.val + j, ht⟩ := by
  intro j
  induction j with
  | zero =>
    intro _ t _
    have : (⟨0, by omega⟩ : Fin (ℓ + 1)) = 0 := rfl
    rw [this, h0]
    congr 1
  | succ j ih =>
    intro hj t ht
    obtain ⟨δ, -, hsh, -⟩ := hstep ⟨j, by omega⟩
    have e1 : (Fin.castSucc (⟨j, by omega⟩ : Fin ℓ)) = ⟨j, by omega⟩ := rfl
    have e2 : (Fin.succ (⟨j, by omega⟩ : Fin ℓ)) = ⟨j + 1, by omega⟩ := rfl
    rw [e1, e2] at hsh
    rw [hsh t ⟨t.val + 1, by omega⟩ rfl, ih (by omega) ⟨t.val + 1, by omega⟩ (by simp; omega)]
    congr 1; ext; simp; omega

theorem walk_ge {u v : Fin k ↪ Fin N} (hu : u ∈ Sel k N) (hv : v ∈ Sel k N)
    (huv : u ≠ v) {ℓ : ℕ} (hw : Walk (Arc k N) u v ℓ) : k ≤ ℓ := by
  obtain ⟨x, h0, hlast, hstep⟩ := hw
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · apply huv; rw [← h0, ← hlast]; rfl
  · have h := shift x h0 hstep ℓ le_rfl ⟨k - 1 - ℓ, by omega⟩ (by simp; omega)
    have e : x ⟨ℓ, by omega⟩ = v := by rw [← hlast]; rfl
    rw [e] at h
    have h1 : (u ⟨(⟨k - 1 - ℓ, (by omega : k - 1 - ℓ < k)⟩ : Fin k).val + ℓ, by simp; omega⟩).val < 3 :=
      ((mem_filter.1 hu).2 _).1 (by simp; omega)
    have h2 := ((mem_filter.1 hv).2 ⟨k - 1 - ℓ, by omega⟩).2 (by simp; omega)
    rw [← h] at h1
    omega

theorem walk_exists (hk : 2 ≤ k) (hN : 3 * k ≤ N) {u w : Fin k ↪ Fin N} (hu : u ∈ Sel k N)
    (hw : w ∈ Sel k N) : Walk (Arc k N) u w (2 * k - 1) := by
  classical
  set Free := univ \ (univ.image u ∪ univ.image w) with hFree
  have hFc : k - 1 ≤ Free.card := by
    have h1 : (univ.image u ∪ univ.image w).card ≤ k + k := by
      calc _ ≤ (univ.image u).card + (univ.image w).card := card_union_le _ _
        _ ≤ (univ : Finset (Fin k)).card + (univ : Finset (Fin k)).card :=
            add_le_add card_image_le card_image_le
        _ = k + k := by simp
    have h2 := card_le_card_sdiff_add_card (s := (univ : Finset (Fin N))) (t := univ.image u ∪ univ.image w)
    rw [card_univ, Fintype.card_fin] at h2
    rw [hFree]; omega
  set g := Free.orderEmbOfFin rfl with hg
  set f : Fin (k - 1) → Fin N := fun i => g (Fin.castLE hFc i) with hf
  have hf_inj : Function.Injective f := fun i j h => Fin.castLE_injective hFc (g.injective h)
  have hf_mem : ∀ i, f i ∈ Free := fun i => orderEmbOfFin_mem Free rfl _
  have hfu : ∀ i t, f i ≠ u t := by
    intro i t h
    have := hf_mem i
    rw [hFree, mem_sdiff, h] at this
    exact this.2 (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have hfw : ∀ i t, f i ≠ w t := by
    intro i t h
    have := hf_mem i
    rw [hFree, mem_sdiff, h] at this
    exact this.2 (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  set z : ℕ → Fin N := fun p =>
    if h1 : p < k then u ⟨p, h1⟩
    else if h2 : p < 2 * k - 1 then f ⟨p - k, by omega⟩
    else if h3 : p < 3 * k - 1 then w ⟨p - (2 * k - 1), by omega⟩
    else ⟨0, by omega⟩ with hz
  have hP : ∀ p q, p < q → q ≤ p + k → q < 3 * k - 1 → z p ≠ z q := by
    intro p q hpq hqk hq3
    simp only [hz]
    split_ifs with a1 a2 a3 a4 a5 a6 a7 a8 a9
    all_goals first
      | omega
      | (intro h; have := u.injective h; simp at this; omega)
      | (exact (hfu _ _).symm)
      | (exact hfw _ _)
      | (exact hfu _ _)
      | (exact (hfw _ _).symm)
      | (intro h
         have m1 := ((mem_filter.1 hu).2 ⟨p, by omega⟩).1 (by simp; omega)
         rw [h] at m1
         exact absurd m1 (not_lt.2 (((mem_filter.1 hw).2 _).2 (by simp; omega))))
      | (intro h; have := hf_inj h; simp at this; omega)
      | (intro h; have := w.injective h; simp at this; omega)
  have hinj : ∀ j, j ≤ 2 * k - 1 → Function.Injective (fun t : Fin k => z (j + t.val)) := by
    intro j hj t t' h
    by_contra hne
    have hne' : t.val ≠ t'.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hP (j + t) (j + t') (by omega) (by omega) (by omega) h
    · exact hP (j + t') (j + t) (by omega) (by omega) (by omega) h.symm
  refine ⟨fun i => ⟨fun t => z (i.val + t.val), hinj i.val (by omega)⟩, ?_, ?_, ?_⟩
  · ext t
    simp only [Function.Embedding.coeFn_mk, Fin.val_zero, zero_add, hz, dif_pos t.2]
  · ext t
    have h1 : ¬ (2 * k - 1 + t.val < k) := by omega
    have h2 : ¬ (2 * k - 1 + t.val < 2 * k - 1) := by omega
    have h3 : 2 * k - 1 + t.val < 3 * k - 1 := by omega
    simp only [Function.Embedding.coeFn_mk, Fin.val_last, hz, dif_neg h1, dif_neg h2, dif_pos h3]
    congr 2; ext; simp
  · intro i
    refine ⟨z (i.val + k), ?_, ?_, ?_⟩
    · intro t
      simp only [Function.Embedding.coeFn_mk, Fin.coe_castSucc]
      exact hP _ _ (by omega) (by omega) (by omega)
    · intro t t' htt'
      simp only [Function.Embedding.coeFn_mk, Fin.coe_castSucc, Fin.val_succ]
      congr 1; omega
    · intro t ht
      simp only [Function.Embedding.coeFn_mk, Fin.val_succ]
      congr 1; omega

theorem sel_gp (hk : 2 ≤ k) (hN : 3 * k ≤ N) : IsGP (Arc k N) (Sel k N) := by
  intro u hu v hv w hw huv huw hvw ⟨m, n, hm, hn, hmin⟩
  have h1 := walk_ge hu hv huv hm
  have h2 := walk_ge hv hw hvw hn
  have h3 := hmin _ (walk_exists hk hN hu hw)
  omega

/-- The marked word: first `k-1` symbols from `e` shifted by 3, last symbol `a`. -/
def mk (hk : 1 ≤ k) (hN : 3 ≤ N) (a : Fin 3) (e : Fin (k - 1) ↪ Fin (N - 3)) : Fin k ↪ Fin N :=
  ⟨fun i => if h : i.val + 1 < k then ⟨(e ⟨i.val, by omega⟩).val + 3, by omega⟩
    else ⟨a.val, by omega⟩, by
    intro i j hij
    simp only at hij
    split_ifs at hij with h1 h2 h2
    · have := e.injective (Fin.ext (by simpa using hij))
      exact Fin.ext (by simpa using this)
    · simp [Fin.ext_iff] at hij; omega
    · simp [Fin.ext_iff] at hij; omega
    · exact Fin.ext (by omega)⟩

theorem mk_apply (hk : 1 ≤ k) (hN : 3 ≤ N) (a : Fin 3) (e : Fin (k - 1) ↪ Fin (N - 3)) (i : Fin k) :
    mk hk hN a e i = if h : i.val + 1 < k then ⟨(e ⟨i.val, by omega⟩).val + 3, by omega⟩
      else ⟨a.val, by omega⟩ := rfl

theorem card_sel (hk : 1 ≤ k) (hN : 3 ≤ N) :
    3 * (N - 3).descFactorial (k - 1) ≤ (Sel k N).card := by
  classical
  have hcard : (univ : Finset (Fin 3 × (Fin (k - 1) ↪ Fin (N - 3)))).card =
      3 * (N - 3).descFactorial (k - 1) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_embedding_eq]; simp
  rw [← hcard]
  refine card_le_card_of_injOn (fun ae => mk hk hN ae.1 ae.2) ?_ ?_
  · intro ae _
    simp only [coe_filter, Sel, Set.mem_setOf_eq, mem_univ, true_and]
    intro i
    constructor
    · intro hi
      rw [mk_apply, dif_neg (show ¬ (i.val + 1 < k) by omega)]
      exact ae.1.2
    · intro hi
      rw [mk_apply, dif_pos hi]
      simp
  · intro ae _ ae' _ h
    have hl := DFunLike.congr_fun h ⟨k - 1, by omega⟩
    simp only [mk_apply, dif_neg (show ¬ (k - 1 + 1 < k) by omega)] at hl
    have ha : ae.1 = ae'.1 := Fin.ext (by simpa using hl)
    have he : ae.2 = ae'.2 := by
      ext t
      have := DFunLike.congr_fun h ⟨t.val, by omega⟩
      simp only [mk_apply, dif_pos (show t.val + 1 < k by omega)] at this
      simpa using this
    exact Prod.ext ha he

end PDGSol

theorem solution (k d : ℕ) (hk : 3 ≤ k) (hd : 2*k ≤ d) :
    3*(k+d-3).descFactorial (k-1) ≤ Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k (k+d)) ∧
    2*(k+d-2).descFactorial (k-1) < Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k (k+d)) := by
  classical
  have hge : 3*(k+d-3).descFactorial (k-1) ≤
      Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k (k+d)) := by
    refine (PDGSol.card_sel (by omega) (by omega)).trans ?_
    unfold Prove2MePermutationDigraphGP.gp
    refine le_csSup ⟨Fintype.card (Fin k ↪ Fin (k + d)), ?_⟩ ⟨_, PDGSol.sel_gp (by omega) (by omega), rfl⟩
    rintro n ⟨S, -, rfl⟩
    exact Finset.card_le_univ S
  refine ⟨hge, lt_of_lt_of_le ?_ hge⟩
  obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
  have e1 : k + d - 2 = (k + d - 3) + 1 := by omega
  rw [hj, e1, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  have hpos : 0 < (k + d - 3).descFactorial j := Nat.descFactorial_pos.2 (by omega)
  have : 2 * (k + d - 3 + 1) < 3 * (k + d - 3 - j) := by omega
  nlinarith
