-- Prove2me | solution 1 for Prove2MePermutationDigraphGP.density_bounds
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:39:54.284955+00:00
-- url     : https://prove2.me/submissions/a41c4acf-ef8d-48c4-a7eb-d7749dfc6e4d

import Definitions.hex_c9.hex_de.Def_Prove2MePermutationDigraphGP
import Mathlib

namespace PDBSel

open Prove2MePermutationDigraphGP Finset

variable {h k N : ℕ}


noncomputable def Sel (h k N : ℕ) : Finset (Fin k ↪ Fin N) :=
  univ.filter (fun u => ∀ i : Fin k, (i.val + 1 = k → (u i).val < h) ∧ (i.val + 1 < k → h ≤ (u i).val))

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

theorem walk_ge {u v : Fin k ↪ Fin N} (hu : u ∈ Sel h k N) (hv : v ∈ Sel h k N)
    (huv : u ≠ v) {ℓ : ℕ} (hw : Walk (Arc k N) u v ℓ) : k ≤ ℓ := by
  obtain ⟨x, h0, hlast, hstep⟩ := hw
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · apply huv; rw [← h0, ← hlast]; rfl
  · have hsh := shift x h0 hstep ℓ le_rfl ⟨k - 1 - ℓ, by omega⟩ (by simp; omega)
    have e : x ⟨ℓ, by omega⟩ = v := by rw [← hlast]; rfl
    rw [e] at hsh
    have h1 : (u ⟨(⟨k - 1 - ℓ, (by omega : k - 1 - ℓ < k)⟩ : Fin k).val + ℓ, by simp; omega⟩).val < h :=
      ((mem_filter.1 hu).2 _).1 (by simp; omega)
    have h2 := ((mem_filter.1 hv).2 ⟨k - 1 - ℓ, by omega⟩).2 (by simp; omega)
    rw [← hsh] at h1
    omega

theorem walk_exists (hk : 2 ≤ k) (hN : 3 * k ≤ N) {u w : Fin k ↪ Fin N} (hu : u ∈ Sel h k N)
    (hw : w ∈ Sel h k N) : Walk (Arc k N) u w (2 * k - 1) := by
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

theorem sel_gp (hk : 2 ≤ k) (hN : 3 * k ≤ N) : IsGP (Arc k N) (Sel h k N) := by
  intro u hu v hv w hw huv huw hvw ⟨m, n, hm, hn, hmin⟩
  have h1 := walk_ge hu hv huv hm
  have h2 := walk_ge hv hw hvw hn
  have h3 := hmin _ (walk_exists hk hN hu hw)
  omega


def mk (hk : 1 ≤ k) (hN : h ≤ N) (a : Fin h) (e : Fin (k - 1) ↪ Fin (N - h)) : Fin k ↪ Fin N :=
  ⟨fun i => if hlt : i.val + 1 < k then ⟨(e ⟨i.val, by omega⟩).val + h, by omega⟩
    else ⟨a.val, by omega⟩, by
    intro i j hij
    simp only at hij
    split_ifs at hij with h1 h2 h2
    · have := e.injective (Fin.ext (by simpa using hij))
      exact Fin.ext (by simpa using this)
    · simp [Fin.ext_iff] at hij; omega
    · simp [Fin.ext_iff] at hij; omega
    · exact Fin.ext (by omega)⟩

theorem mk_apply (hk : 1 ≤ k) (hN : h ≤ N) (a : Fin h) (e : Fin (k - 1) ↪ Fin (N - h)) (i : Fin k) :
    mk hk hN a e i = if hlt : i.val + 1 < k then ⟨(e ⟨i.val, by omega⟩).val + h, by omega⟩
      else ⟨a.val, by omega⟩ := rfl

theorem card_sel (hk : 1 ≤ k) (hN : h ≤ N) :
    h * (N - h).descFactorial (k - 1) ≤ (Sel h k N).card := by
  classical
  have hcard : (univ : Finset (Fin h × (Fin (k - 1) ↪ Fin (N - h)))).card =
      h * (N - h).descFactorial (k - 1) := by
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

end PDBSel

namespace PDBSol

open Prove2MePermutationDigraphGP Finset

theorem walk_iff {V : Type*} (E : V → V → Prop) (u v : V) (m : ℕ) :
    Walk E u v m ↔ ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, E (f i) (f (i + 1)) := by
  constructor
  · rintro ⟨w, h0, hm, hs⟩
    refine ⟨fun i => if h : i < m + 1 then w ⟨i, h⟩ else v, ?_, ?_, ?_⟩
    · simp only [dif_pos (show 0 < m + 1 by omega)]; exact h0
    · simp only [dif_pos (show m < m + 1 by omega)]; exact hm
    · intro i hi
      simp only [dif_pos (show i < m + 1 by omega), dif_pos (show i + 1 < m + 1 by omega)]
      exact hs ⟨i, hi⟩
  · rintro ⟨f, h0, hm, hs⟩
    exact ⟨fun i => f i, h0, hm, fun i => hs i i.2⟩

theorem walk_trans {V : Type*} {E : V → V → Prop} {u v w : V} {m n : ℕ}
    (h1 : Walk E u v m) (h2 : Walk E v w n) : Walk E u w (m + n) := by
  rw [walk_iff] at *
  obtain ⟨f, f0, fm, fs⟩ := h1
  obtain ⟨g, g0, gn, gs⟩ := h2
  refine ⟨fun i => if i ≤ m then f i else g (i - m), by simp [f0], ?_, ?_⟩
  · by_cases hn : n = 0
    · subst hn; simp only [add_zero, le_refl, if_true]; rw [fm, ← g0, gn]
    · simp only [show ¬ (m + n ≤ m) by omega, if_false, show m + n - m = n by omega, gn]
  · intro i hi
    by_cases h1 : i + 1 ≤ m
    · simp only [h1, show i ≤ m by omega, if_true]; exact fs i (by omega)
    · by_cases h2 : i = m
      · subst h2
        simp only [le_refl, if_true, h1, if_false, show i + 1 - i = 0 + 1 by omega]
        rw [fm, ← g0]; exact gs 0 (by omega)
      · simp only [show ¬ i ≤ m by omega, h1, if_false, show i + 1 - m = (i - m) + 1 by omega]
        exact gs (i - m) (by omega)

variable {k N : ℕ}

def act (σ : Equiv.Perm (Fin N)) (x : Fin k ↪ Fin N) : Fin k ↪ Fin N := x.trans σ.toEmbedding

theorem act_apply (σ : Equiv.Perm (Fin N)) (x : Fin k ↪ Fin N) (i : Fin k) :
    act σ x i = σ (x i) := rfl

theorem act_mul (σ τ : Equiv.Perm (Fin N)) (x : Fin k ↪ Fin N) :
    act (σ * τ) x = act σ (act τ x) := by
  ext i; simp [act_apply, Equiv.Perm.mul_apply]

theorem act_inv (σ : Equiv.Perm (Fin N)) (x : Fin k ↪ Fin N) : act σ⁻¹ (act σ x) = x := by
  ext i; simp [act_apply]

theorem act_inj (σ : Equiv.Perm (Fin N)) : Function.Injective (act (k := k) σ) := by
  intro x y h
  rw [← act_inv σ x, h, act_inv]

theorem arc_act (σ : Equiv.Perm (Fin N)) {u v : Fin k ↪ Fin N} (h : Arc k N u v) :
    Arc k N (act σ u) (act σ v) := by
  obtain ⟨δ, h1, h2, h3⟩ := h
  refine ⟨σ δ, fun i => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · rw [act_apply]; exact fun e => h1 i (σ.injective e)
  · rw [act_apply, act_apply, h2 i j hij]
  · rw [act_apply, h3 i hi]

theorem walk_act (σ : Equiv.Perm (Fin N)) {u v : Fin k ↪ Fin N} {m : ℕ}
    (h : Walk (Arc k N) u v m) : Walk (Arc k N) (act σ u) (act σ v) m := by
  obtain ⟨w, h0, hm, hs⟩ := h
  exact ⟨fun i => act σ (w i), by simp only [h0], by simp only [hm], fun i => arc_act σ (hs i)⟩

theorem walk_act_iff (σ : Equiv.Perm (Fin N)) {u v : Fin k ↪ Fin N} {m : ℕ} :
    Walk (Arc k N) (act σ u) (act σ v) m ↔ Walk (Arc k N) u v m := by
  constructor
  · intro h
    have := walk_act σ⁻¹ h
    rwa [act_inv, act_inv] at this
  · exact walk_act σ

/-- The word `0,1,…,2k-1,k-1,…,0`. -/
def wd (k p : ℕ) : ℕ := if p < 2 * k then p else k - 1 - (p - 2 * k)

theorem wd_lt (k p : ℕ) (_hk : 1 ≤ k) : wd k p < 2 * k := by
  unfold wd; split_ifs <;> omega

theorem wd_ne (_hk : 1 ≤ k) {p q : ℕ} (hpq : p < q) (hqp : q ≤ p + k) (hq : q < 3 * k) :
    wd k p ≠ wd k q := by
  unfold wd; split_ifs <;> omega

def winF (N : ℕ) (hN : 2 * k ≤ N) (i : ℕ) (t : Fin k) : Fin N :=
  ⟨wd k (i + t), by have := wd_lt k (i + t) (by have := t.2; omega); omega⟩

theorem winF_inj (hk : 1 ≤ k) (hN : 2 * k ≤ N) {i : ℕ} (hi : i ≤ 2 * k) :
    Function.Injective (winF N hN i) := by
  intro s t hst
  by_contra hne
  have hne' : s.val ≠ t.val := fun e => hne (Fin.ext e)
  simp only [winF, Fin.mk.injEq] at hst
  rcases lt_or_gt_of_ne hne' with h | h
  · exact wd_ne hk (show i + s < i + t by omega) (by omega) (by omega) hst
  · exact wd_ne hk (show i + t < i + s by omega) (by omega) (by omega) hst.symm

noncomputable def P (hk : 1 ≤ k) (hN : 2 * k ≤ N) (i : ℕ) : Fin k ↪ Fin N :=
  if hi : i ≤ 2 * k then ⟨winF N hN i, winF_inj hk hN hi⟩ else ⟨winF N hN 0, winF_inj hk hN (by omega)⟩

theorem P_apply (hk : 1 ≤ k) (hN : 2 * k ≤ N) {i : ℕ} (hi : i ≤ 2 * k) (t : Fin k) :
    (P hk hN i t).val = wd k (i + t) := by
  simp [P, hi, winF]

theorem arc_P (hk : 1 ≤ k) (hN : 2 * k ≤ N) {i : ℕ} (hi : i < 2 * k) :
    Arc k N (P hk hN i) (P hk hN (i + 1)) := by
  refine ⟨⟨wd k (i + k), by have := wd_lt k (i + k) hk; omega⟩, fun t => ?_, fun s t hst => ?_,
    fun t ht => ?_⟩
  · intro h
    have := congrArg Fin.val h
    rw [P_apply hk hN hi.le] at this
    exact wd_ne hk (show i + t < i + k by omega) (by omega) (by omega) this
  · apply Fin.ext
    rw [P_apply hk hN (by omega), P_apply hk hN hi.le, hst]
    congr 1; omega
  · apply Fin.ext
    rw [P_apply hk hN (by omega)]
    simp only
    congr 1; omega

theorem walk_P (hk : 1 ≤ k) (hN : 2 * k ≤ N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * k) :
    Walk (Arc k N) (P hk hN i) (P hk hN j) (j - i) := by
  rw [walk_iff]
  refine ⟨fun s => P hk hN (i + s), by simp, by simp only [show i + (j - i) = j by omega], ?_⟩
  intro s hs
  simp only [show i + (s + 1) = (i + s) + 1 by ring]
  exact arc_P hk hN (by omega)

theorem word (hk : 1 ≤ k) {f : ℕ → (Fin k ↪ Fin N)} {m : ℕ}
    (hs : ∀ i < m, Arc k N (f i) (f (i + 1))) :
    ∃ x : ℕ → Fin N, (∀ t ≤ m, ∀ i : Fin k, f t i = x (t + i)) ∧
      (∀ p q, p < q → q ≤ p + k → q ≤ m + k - 1 → x p ≠ x q) := by
  let x : ℕ → Fin N := fun p => if hp : p < k then f 0 ⟨p, hp⟩ else f (p - (k - 1)) ⟨k - 1, by omega⟩
  have hx : ∀ t ≤ m, ∀ i : Fin k, f t i = x (t + i) := by
    intro t
    induction t with
    | zero =>
      intro _ i
      simp only [x, zero_add, dif_pos i.2]
    | succ t ih =>
      intro ht i
      obtain ⟨δ, _, h2, h3⟩ := hs t (by omega)
      by_cases hi : i.val + 1 < k
      · rw [h2 i ⟨i.val + 1, hi⟩ rfl, ih (by omega) ⟨i.val + 1, hi⟩]
        congr 1; simp; omega
      · have hik : i = ⟨k - 1, by omega⟩ := Fin.ext (by simp; omega)
        simp only [x, dif_neg (show ¬ (t + 1 + i.val < k) by omega)]
        rw [show t + 1 + i.val - (k - 1) = t + 1 by omega, hik]
  refine ⟨x, hx, ?_⟩
  intro p q hpq hqp hqm
  by_cases hd : q = p + k
  · obtain ⟨δ, h1, _, h3⟩ := hs p (by omega)
    rw [← show f p ⟨0, by omega⟩ = x p by rw [hx p (by omega)]; rfl]
    rw [← show f (p + 1) ⟨k - 1, by omega⟩ = x q by rw [hx (p + 1) (by omega)]; congr 1; simp; omega]
    rw [h3 _ (by simp; omega)]
    exact h1 _
  · set t := q - (k - 1) with ht
    have e1 : f t ⟨p - t, by omega⟩ = x p := by rw [hx t (by omega)]; congr 1; simp; omega
    have e2 : f t ⟨q - t, by omega⟩ = x q := by rw [hx t (by omega)]; congr 1; simp; omega
    rw [← e1, ← e2]
    intro hc
    have := Fin.ext_iff.1 ((f t).injective hc)
    simp at this; omega

theorem geo (hk : 2 ≤ k) (hN : 2 * k ≤ N) {m : ℕ} (hw : Walk (Arc k N) (P (by omega) hN 0) (P (by omega) hN (2 * k)) m) :
    2 * k ≤ m := by
  rw [walk_iff] at hw
  obtain ⟨f, f0, fm, fs⟩ := hw
  obtain ⟨x, hx, hd⟩ := word (by omega) fs
  have hu : ∀ i (hi : i < k), (x i).val = i := by
    intro i hi
    have := hx 0 (by omega) ⟨i, hi⟩
    rw [f0, zero_add] at this
    rw [← this, P_apply _ _ (by omega)]
    simp [wd]; omega
  have hv : ∀ i (hi : i < k), (x (m + i)).val = k - 1 - i := by
    intro i hi
    have := hx m le_rfl ⟨i, hi⟩
    rw [fm] at this
    rw [← this, P_apply _ _ le_rfl]
    simp [wd]
  by_contra hlt
  push Not at hlt
  have hv0 := hv 0 (by omega)
  rw [add_zero] at hv0
  rcases Nat.lt_or_ge m (k - 1) with h1 | h1
  · have := hu m (by omega); omega
  rcases Nat.eq_or_lt_of_le h1 with h2 | h2
  · subst h2
    have a1 := hv 1 (by omega)
    have a2 := hu (k - 2) (by omega)
    apply hd (k - 2) (k - 1 + 1) (by omega) (by omega) (by omega)
    apply Fin.ext; rw [a1, a2]; omega
  · have a2 := hu (k - 1) (by omega)
    apply hd (k - 1) m (by omega) (by omega) (by omega)
    apply Fin.ext; rw [a2, hv0]; omega

theorem geo_seg (hk : 2 ≤ k) (hN : 2 * k ≤ N) {i l : ℕ} (hil : i ≤ l) (hl : l ≤ 2 * k) {m : ℕ}
    (hw : Walk (Arc k N) (P (by omega) hN i) (P (by omega) hN l) m) : l - i ≤ m := by
  have h1 := walk_P (by omega : 1 ≤ k) hN (Nat.zero_le i) (by omega)
  have h2 := walk_P (by omega : 1 ≤ k) hN hl le_rfl
  have := geo hk hN (walk_trans (walk_trans h1 hw) h2)
  omega

theorem P_ne (hk : 2 ≤ k) (hN : 2 * k ≤ N) {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * k) :
    P (by omega) hN i ≠ P (by omega) hN j := by
  intro he
  have hw : Walk (Arc k N) (P (by omega) hN i) (P (by omega) hN j) 0 :=
    ⟨fun _ => P (by omega) hN i, rfl, he, fun t => t.elim0⟩
  have := geo_seg hk hN hij.le hj hw
  omega

theorem three (hk : 2 ≤ k) (hN : 2 * k ≤ N) {S : Finset (Fin k ↪ Fin N)} (hS : IsGP (Arc k N) S)
    (σ : Equiv.Perm (Fin N)) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hl : l ≤ 2 * k)
    (hi : act σ (P (by omega) hN i) ∈ S) (hj : act σ (P (by omega) hN j) ∈ S)
    (hl' : act σ (P (by omega) hN l) ∈ S) : False := by
  have hk1 : 1 ≤ k := by omega
  apply hS _ hi _ hj _ hl'
    (fun e => P_ne hk hN hij (by omega) (act_inj σ e))
    (fun e => P_ne hk hN (hij.trans hjl) hl (act_inj σ e))
    (fun e => P_ne hk hN hjl hl (act_inj σ e))
  refine ⟨j - i, l - j, walk_act σ (walk_P hk1 hN hij.le (by omega)),
    walk_act σ (walk_P hk1 hN hjl.le hl), fun l' hw => ?_⟩
  rw [walk_act_iff] at hw
  have := geo_seg hk hN (hij.trans hjl).le hl hw
  omega

theorem per_sigma (hk : 2 ≤ k) (hN : 2 * k ≤ N) {S : Finset (Fin k ↪ Fin N)} (hS : IsGP (Arc k N) S)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i ∈ range (2 * k + 1), (if act σ (P (by omega) hN i) ∈ S then 1 else 0) ≤ 2 := by
  classical
  rw [sum_boole]
  simp only [Nat.cast_id]
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  simp only [mem_filter, mem_range] at ha hb hc
  have T : ∀ x y z, x < y → y < z → z < 2 * k + 1 → act σ (P (by omega) hN x) ∈ S →
      act σ (P (by omega) hN y) ∈ S → act σ (P (by omega) hN z) ∈ S → False :=
    fun x y z hxy hyz hz h1 h2 h3 => three hk hN hS σ hxy hyz (by omega) h1 h2 h3
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | exact T a b c (by omega) (by omega) (by omega) ha.2 hb.2 hc.2
    | exact T a c b (by omega) (by omega) (by omega) ha.2 hc.2 hb.2
    | exact T b a c (by omega) (by omega) (by omega) hb.2 ha.2 hc.2
    | exact T b c a (by omega) (by omega) (by omega) hb.2 hc.2 ha.2
    | exact T c a b (by omega) (by omega) (by omega) hc.2 ha.2 hb.2
    | exact T c b a (by omega) (by omega) (by omega) hc.2 hb.2 ha.2

open Classical in
noncomputable def cnt (S : Finset (Fin k ↪ Fin N)) (x : Fin k ↪ Fin N) : ℕ :=
  ∑ σ : Equiv.Perm (Fin N), if act σ x ∈ S then 1 else 0

theorem act_smul (σ : Equiv.Perm (Fin N)) (x : Fin k ↪ Fin N) : act σ x = σ • x := by
  ext i; simp [act_apply, Function.Embedding.smul_apply, Equiv.Perm.smul_def]

theorem trans_ex (x y : Fin k ↪ Fin N) : ∃ τ : Equiv.Perm (Fin N), act τ x = y := by
  have := Equiv.Perm.isMultiplyPretransitive (Fin N) k
  obtain ⟨τ, hτ⟩ := (MulAction.isMultiplyPretransitive_iff.1 this) x y
  exact ⟨τ, by rw [act_smul, hτ]⟩

theorem cnt_eq (S : Finset (Fin k ↪ Fin N)) (x y : Fin k ↪ Fin N) : cnt S y = cnt S x := by
  classical
  obtain ⟨τ, rfl⟩ := trans_ex x y
  unfold cnt
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => by simp [act_mul])

theorem sum_cnt (S : Finset (Fin k ↪ Fin N)) :
    ∑ x : Fin k ↪ Fin N, cnt S x = N.factorial * S.card := by
  classical
  unfold cnt
  rw [Finset.sum_comm]
  have : ∀ σ : Equiv.Perm (Fin N), (∑ x : Fin k ↪ Fin N, if act σ x ∈ S then 1 else 0) = S.card := by
    intro σ
    rw [Fintype.sum_bijective (act σ) ((act_inj σ).bijective_of_finite) _ (fun y => if y ∈ S then 1 else 0)
      (fun x => rfl)]
    rw [sum_boole]; simp
  simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

theorem upper (hk : 2 ≤ k) (hN : 2 * k ≤ N) {S : Finset (Fin k ↪ Fin N)} (hS : IsGP (Arc k N) S) :
    (2 * k + 1) * S.card ≤ 2 * N.descFactorial k := by
  classical
  set x0 := P (by omega) hN 0
  have hc : ∀ x, cnt S x = cnt S x0 := fun x => cnt_eq S x0 x
  have h1 : N.descFactorial k * cnt S x0 = N.factorial * S.card := by
    rw [← sum_cnt S, sum_congr rfl (fun x _ => hc x), sum_const, card_univ,
      Fintype.card_embedding_eq]
    simp
  have h2 : (2 * k + 1) * cnt S x0 ≤ 2 * N.factorial := by
    have := sum_le_sum (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin N)))) => per_sigma hk hN hS σ)
    rw [sum_comm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at this
    have e : ∀ i ∈ range (2 * k + 1),
        (∑ σ : Equiv.Perm (Fin N), if act σ (P (by omega) hN i) ∈ S then 1 else 0) = cnt S x0 := by
      intro i _; rw [← hc (P (by omega) hN i)]; rfl
    rw [sum_congr rfl e, sum_const, card_range, smul_eq_mul] at this
    linarith
  have hf : 0 < N.factorial := Nat.factorial_pos N
  have h3 : N.factorial * ((2 * k + 1) * S.card) ≤ N.factorial * (2 * N.descFactorial k) := by
    calc N.factorial * ((2 * k + 1) * S.card) = (2 * k + 1) * (N.descFactorial k * cnt S x0) := by
          rw [h1]; ring
      _ = N.descFactorial k * ((2 * k + 1) * cnt S x0) := by ring
      _ ≤ N.descFactorial k * (2 * N.factorial) := Nat.mul_le_mul_left _ h2
      _ = N.factorial * (2 * N.descFactorial k) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hf

end PDBSol

namespace PDBLow

theorem ineqA {k N h : ℕ} (hk : 2 ≤ k) (hN : 3 * k ≤ N) (_hh : 1 ≤ h) (hkh : k * h ≤ N) :
    ∀ j, j ≤ k - 1 → (N - 1).descFactorial j * (k - 1) ^ j ≤ (N - h).descFactorial j * k ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hk3 : h ≤ N := by nlinarith
    have key : (N - 1 - j) * (k - 1) ≤ (N - h - j) * k := by
      have e1 : ((N - 1 - j : ℕ) : ℤ) = N - 1 - j := by omega
      have e2 : ((N - h - j : ℕ) : ℤ) = N - h - j := by
        have : 2 * h ≤ k * h := Nat.mul_le_mul_right h hk
        have : h + j ≤ N := by omega
        omega
      have e3 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
      zify
      rw [e1, e2, e3]
      have : (k : ℤ) * h ≤ N := by exact_mod_cast hkh
      nlinarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have := ih (by omega)
    calc (N - 1 - j) * (N - 1).descFactorial j * ((k - 1) ^ j * (k - 1))
        = ((N - 1).descFactorial j * (k - 1) ^ j) * ((N - 1 - j) * (k - 1)) := by ring
      _ ≤ ((N - h).descFactorial j * k ^ j) * ((N - h - j) * k) := Nat.mul_le_mul this key
      _ = (N - h - j) * (N - h).descFactorial j * (k ^ j * k) := by ring

theorem ineqE (K : ℕ) (hK : 1 ≤ K) : ((K : ℝ) + 1) ^ K ≤ Real.exp 1 * (K : ℝ) ^ K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : 1 + 1 / (K : ℝ) ≤ Real.exp (1 / K) := by
    have := Real.add_one_le_exp (1 / (K : ℝ)); linarith
  have h2 : (1 + 1 / (K : ℝ)) ^ K ≤ Real.exp 1 := by
    calc (1 + 1 / (K : ℝ)) ^ K ≤ (Real.exp (1 / K)) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : ((K : ℝ) + 1) ^ K = (K : ℝ) ^ K * (1 + 1 / K) ^ K := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h3]
  have : (0 : ℝ) ≤ (K : ℝ) ^ K := by positivity
  nlinarith

end PDBLow

theorem solution (k d : ℕ) (hk : 3 ≤ k) (hd : 2*k ≤ d) :
    let density := (Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k (k+d)) : ℝ)/((k+d).descFactorial k : ℝ)
    (2 : ℝ)/(3*Real.exp 1*k) ≤ density ∧ density ≤ 2/(2*k+1) := by
  classical
  intro density
  set N := k + d with hNdef
  have hN3 : 3 * k ≤ N := by omega
  have hD : 0 < N.descFactorial k := Nat.descFactorial_pos.2 (by omega)
  have hDr : (0 : ℝ) < N.descFactorial k := by exact_mod_cast hD
  have hbdd : BddAbove {n | ∃ S : Finset (Fin k ↪ Fin N),
      Prove2MePermutationDigraphGP.IsGP (Prove2MePermutationDigraphGP.Arc k N) S ∧ n = S.card} :=
    ⟨Fintype.card (Fin k ↪ Fin N), by rintro n ⟨S, -, rfl⟩; exact Finset.card_le_univ S⟩
  constructor
  · -- lower bound via the marker set with `h = N / k`
    set h := N / k with hhdef
    have hkh : k * h ≤ N := Nat.mul_div_le N k
    have hkh2 : N < k * h + k := by
      have := Nat.lt_mul_div_succ N (show 0 < k by omega)
      rw [hhdef]; linarith
    have hh1 : 3 ≤ h := by
      rw [hhdef]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    have hgp : h * (N - h).descFactorial (k - 1) ≤
        Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k N) := by
      refine (PDBSel.card_sel (by omega) (by nlinarith)).trans ?_
      unfold Prove2MePermutationDigraphGP.gp
      exact le_csSup hbdd ⟨_, PDBSel.sel_gp (by omega) hN3, rfl⟩
    have hA := PDBLow.ineqA (by omega) hN3 (by omega) hkh (k - 1) le_rfl
    have hB : 2 * N ≤ 3 * (k * h) := by
      set t := k * h
      omega
    have hE := PDBLow.ineqE (k - 1) (by omega)
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hk1] at hE
    have hDe : N.descFactorial k = N * (N - 1).descFactorial (k - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
      rw [Nat.succ_descFactorial_succ]
      congr 1; omega
    -- real versions
    set A : ℝ := (((N - 1).descFactorial (k - 1) : ℕ) : ℝ)
    set B : ℝ := (((N - h).descFactorial (k - 1) : ℕ) : ℝ)
    set a : ℝ := ((k - 1 : ℕ) : ℝ) ^ (k - 1)
    set b : ℝ := (k : ℝ) ^ (k - 1)
    have hAr : A * a ≤ B * b := by
      have := hA; simp only [A, B, a, b]; exact_mod_cast this
    have hBr : 2 * (N : ℝ) ≤ 3 * ((k : ℝ) * h) := by exact_mod_cast hB
    have ha : 0 < a := by
      simp only [a]; apply pow_pos; have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
      linarith
    have hB0 : 0 ≤ B := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hDr' : ((N.descFactorial k : ℕ) : ℝ) = N * A := by rw [hDe]; push_cast; rfl
    have key : 2 * (N * A) ≤ 3 * Real.exp 1 * k * (h * B) := by
      have s1 : 2 * (N * A) * a ≤ 3 * Real.exp 1 * k * (h * B) * a := by
        calc 2 * (N * A) * a = 2 * N * (A * a) := by ring
          _ ≤ 2 * N * (B * b) := by gcongr
          _ = (2 * N) * B * b := by ring
          _ ≤ (3 * (k * h)) * B * b := by gcongr
          _ = 3 * k * h * B * b := by ring
          _ ≤ 3 * k * h * B * (Real.exp 1 * a) := by gcongr
          _ = 3 * Real.exp 1 * k * (h * B) * a := by ring
      exact le_of_mul_le_mul_right s1 ha
    have hgpr : (h : ℝ) * B ≤ (Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k N) : ℝ) := by
      simp only [B]; exact_mod_cast hgp
    show (2 : ℝ) / (3 * Real.exp 1 * k) ≤
      (Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k N) : ℝ) / (N.descFactorial k : ℝ)
    rw [div_le_div_iff₀ (by positivity) hDr, hDr']
    have : 3 * Real.exp 1 * k * (h * B) ≤ 3 * Real.exp 1 * k *
        (Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k N) : ℝ) :=
      mul_le_mul_of_nonneg_left hgpr (by positivity)
    linarith
  · have hne : {n | ∃ S : Finset (Fin k ↪ Fin N),
        Prove2MePermutationDigraphGP.IsGP (Prove2MePermutationDigraphGP.Arc k N) S ∧ n = S.card}.Nonempty :=
      ⟨0, ∅, fun u hu => by simp at hu, rfl⟩
    obtain ⟨S, hS, hgpS⟩ := Nat.sSup_mem hne hbdd
    have hup := PDBSol.upper (by omega) (by omega) hS
    show (Prove2MePermutationDigraphGP.gp (Prove2MePermutationDigraphGP.Arc k N) : ℝ) / (N.descFactorial k : ℝ) ≤ 2 / (2 * k + 1)
    unfold Prove2MePermutationDigraphGP.gp
    rw [hgpS, div_le_div_iff₀ hDr (by positivity)]
    have : ((2 * k + 1) * S.card : ℕ) ≤ (2 * N.descFactorial k : ℕ) := hup
    have hr : ((2 * k + 1 : ℕ) : ℝ) * S.card ≤ 2 * (N.descFactorial k : ℝ) := by exact_mod_cast this
    push_cast at hr
    linarith
