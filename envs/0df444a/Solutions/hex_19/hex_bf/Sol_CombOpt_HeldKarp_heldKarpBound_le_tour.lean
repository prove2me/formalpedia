-- Prove2me | solution 1 for CombOpt.HeldKarp.heldKarpBound_le_tour
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:00:03.172608+00:00
-- url     : https://prove2.me/submissions/c39bac5c-1741-4305-b9b2-f4e5e734b2fa

import Mathlib
import Definitions.hex_e6.hex_6b.Def_CombOpt_HeldKarp_Graph_heldKarpBound
import Definitions.hex_fb.hex_57.Def_CombOpt_HeldKarp_Graph_IsTour

open CombOpt.HeldKarp (Graph)

namespace HKOneTree

variable {V E : Type*} {G : CombOpt.HeldKarp.Graph V E}

/-! ### Walks as lists -/

theorem support_length : ∀ {u w : V} (p : G.Walk u w), p.support.length = p.edges.length + 1
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ p => by
    simp [Graph.Walk.support, Graph.Walk.edges, support_length p]

theorem support_zero : ∀ {u w : V} (p : G.Walk u w),
    p.support[0]'(by rw [support_length]; omega) = u
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ => rfl

theorem support_last : ∀ {u w : V} (p : G.Walk u w),
    p.support[p.edges.length]'(by rw [support_length]; omega) = w
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ p => by
    simp only [Graph.Walk.support, Graph.Walk.edges, List.length_cons, List.getElem_cons_succ]
    exact support_last p

theorem walk_ends : ∀ {u w : V} (p : G.Walk u w) (i : ℕ) (hi : i < p.edges.length),
    G.ends (p.edges[i]) = s(p.support[i]'(by rw [support_length]; omega),
      p.support[i+1]'(by rw [support_length]; omega))
  | _, _, .nil _, i, hi => by simp [Graph.Walk.edges] at hi
  | _, _, .cons e h p, 0, _ => by
    simp only [Graph.Walk.support, Graph.Walk.edges, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [h, support_zero]
  | _, _, .cons e h p, i+1, hi => by
    simp only [Graph.Walk.support, Graph.Walk.edges, List.getElem_cons_succ]
    exact walk_ends p i (by simpa [Graph.Walk.edges] using hi)

theorem gidx {α : Type*} (L : List α) (a b : ℕ) (ha : a < L.length) (hb : b < L.length)
    (h : a = b) : L[a] = L[b] := by subst h; rfl

/-! ### A tour, numbered from `v₁` -/

structure TourData (G : CombOpt.HeldKarp.Graph V E) (v₁ : V) (k : ℕ) (ν : ℕ → V) (ε : ℕ → E) : Prop where
  two_le : 2 ≤ k
  ν_inj : ∀ i j, i < k → j < k → ν i = ν j → i = j
  ν_surj : ∀ u, ∃ i < k, ν i = u
  ε_inj : ∀ i j, i < k → j < k → ε i = ε j → i = j
  ends : ∀ i, i + 1 < k → G.ends (ε i) = s(ν i, ν (i+1))
  ends_last : G.ends (ε (k-1)) = s(ν (k-1), ν 0)
  ν0 : ν 0 = v₁

section Abstract

variable [DecidableEq E] {v₁ : V} {k : ℕ} {ν : ℕ → V} {ε : ℕ → E}

noncomputable def idx (D : TourData G v₁ k ν ε) (u : V) : ℕ := Classical.choose (D.ν_surj u)

theorem idx_lt (D : TourData G v₁ k ν ε) (u : V) : idx D u < k :=
  (Classical.choose_spec (D.ν_surj u)).1

theorem ν_idx (D : TourData G v₁ k ν ε) (u : V) : ν (idx D u) = u :=
  (Classical.choose_spec (D.ν_surj u)).2

theorem idx_ν (D : TourData G v₁ k ν ε) {i : ℕ} (hi : i < k) : idx D (ν i) = i :=
  D.ν_inj _ _ (idx_lt D _) hi (ν_idx D _)

/-- The tour without its two edges at `v₁`. -/
def P (k : ℕ) (ε : ℕ → E) : Finset E := (Finset.Ico 1 (k-1)).image ε

theorem memP {x : E} (hx : x ∈ P k ε) : ∃ i, 1 ≤ i ∧ i + 2 ≤ k ∧ ε i = x := by
  simp only [P, Finset.mem_image, Finset.mem_Ico] at hx
  obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hx
  exact ⟨i, h1, by omega, rfl⟩

theorem stepP (D : TourData G v₁ k ν ε) {x : E} {a b : V} (hx : x ∈ P k ε)
    (h : G.ends x = s(a, b)) : ∃ i, 1 ≤ i ∧ i + 2 ≤ k ∧ ε i = x ∧
      ((idx D a = i ∧ idx D b = i+1) ∨ (idx D a = i+1 ∧ idx D b = i)) := by
  obtain ⟨i, h1, h2, rfl⟩ := memP hx
  refine ⟨i, h1, h2, rfl, ?_⟩
  rw [D.ends i (by omega)] at h
  rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; rw [← ha, ← hb, idx_ν D (by omega), idx_ν D (by omega)]; exact ⟨rfl, rfl⟩
  · right; rw [← ha, ← hb, idx_ν D (by omega), idx_ν D (by omega)]; exact ⟨rfl, rfl⟩

theorem uniqP (D : TourData G v₁ k ν ε) {x y : E} (hx : x ∈ P k ε) (hy : y ∈ P k ε)
    (h : G.ends x = G.ends y) : x = y := by
  obtain ⟨i, h1, h2, rfl⟩ := memP hx
  have he := D.ends i (by omega)
  rw [h] at he
  obtain ⟨i', _, _, rfl, hi'⟩ := stepP D hy he
  rw [idx_ν D (by omega), idx_ν D (by omega)] at hi'
  have : i = i' := by omega
  rw [this]

theorem mono (D : TourData G v₁ k ν ε) : ∀ {v b : V} (q : G.Walk v b) (a : V) (x : E),
    x ∈ P k ε → G.ends x = s(a, v) → x ∉ q.edges → q.edges.Nodup →
    (∀ y ∈ q.edges, y ∈ P k ε) →
    ((idx D v : ℤ) - idx D a) * q.edges.length = (idx D b : ℤ) - idx D v
  | _, _, .nil _, _, _, _, _, _, _, _ => by simp [Graph.Walk.edges]
  | v, b, .cons (v := v') y h q', a, x, hx, hxe, hxq, hnd, hP => by
    simp only [Graph.Walk.edges, List.mem_cons, not_or, List.nodup_cons,
      forall_eq_or_imp] at hxq hnd hP
    have IH := mono D q' v y hP.1 h hnd.1 hnd.2 hP.2
    obtain ⟨i, -, -, -, hi⟩ := stepP D hx hxe
    obtain ⟨i', -, -, -, hi'⟩ := stepP D hP.1 h
    by_cases hva : idx D v' = idx D a
    · have hv : v' = a := by rw [← ν_idx D v', ← ν_idx D a, hva]
      subst hv
      exact absurd (uniqP D hx hP.1 (by rw [h, hxe, Sym2.eq_swap])) hxq.1
    · have hd : (idx D v' : ℤ) - idx D v = idx D v - idx D a := by omega
      simp only [Graph.Walk.edges, List.length_cons]
      push_cast
      linear_combination IH - ((q'.edges.length : ℤ) + 1) * hd

theorem forestP (D : TourData G v₁ k ν ε) : G.IsForest (P k ε) := by
  rintro ⟨w, q, ⟨hnd, -, hlen⟩, hP⟩
  match q, hnd, hlen, hP with
  | .nil _, _, hlen, _ => simp [Graph.Walk.edges] at hlen
  | .cons (v := v') y h q', hnd, _, hP =>
    simp only [Graph.Walk.edges, List.mem_cons, List.nodup_cons,
      forall_eq_or_imp] at hnd hP
    have := mono D q' w y hP.1 h hnd.1 hnd.2 hP.2
    obtain ⟨i, -, -, -, hi⟩ := stepP D hP.1 h
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;> push_cast at this <;>
      nlinarith

theorem connP (D : TourData G v₁ k ν ε) : ∀ d i, 1 ≤ i → i + d + 1 ≤ k →
    (∃ p : G.Walk (ν i) (ν (i+d)), ∀ e ∈ p.edges, e ∈ P k ε) ∧
    (∃ p : G.Walk (ν (i+d)) (ν i), ∀ e ∈ p.edges, e ∈ P k ε)
  | 0, i, _, _ => ⟨⟨.nil _, by simp [Graph.Walk.edges]⟩, ⟨.nil _, by simp [Graph.Walk.edges]⟩⟩
  | d+1, i, h1, h2 => by
    have hup := (connP D d (i+1) (by omega) (by omega)).1
    have hdn := (connP D d i h1 (by omega)).2
    obtain ⟨p, hp⟩ := hup
    obtain ⟨p', hp'⟩ := hdn
    have hmem : ∀ j, 1 ≤ j → j + 2 ≤ k → ε j ∈ P k ε := fun j a b => by
      simp only [P, Finset.mem_image, Finset.mem_Ico]; exact ⟨j, ⟨a, by omega⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [show i + (d+1) = i + 1 + d by omega]
      refine ⟨.cons (ε i) (D.ends i (by omega)) p, ?_⟩
      simp only [Graph.Walk.edges, List.mem_cons, forall_eq_or_imp]
      exact ⟨hmem i h1 (by omega), hp⟩
    · have he : G.ends (ε (i+d)) = s(ν (i + (d+1)), ν (i+d)) := by
        rw [D.ends _ (by omega), Sym2.eq_swap]; rfl
      refine ⟨.cons (ε (i+d)) he p', ?_⟩
      simp only [Graph.Walk.edges, List.mem_cons, forall_eq_or_imp]
      exact ⟨hmem _ (by omega) (by omega), hp'⟩

theorem spanningP (D : TourData G v₁ k ν ε) : G.IsSpanningTreeDelete v₁ (P k ε) := by
  refine ⟨?_, ?_, forestP D⟩
  · intro x hx hv
    obtain ⟨i, h1, h2, rfl⟩ := memP hx
    rw [D.ends i (by omega), Sym2.mem_iff, ← D.ν0] at hv
    rcases hv with hv | hv
    · have := D.ν_inj _ _ (by omega) (by omega) hv; omega
    · have := D.ν_inj _ _ (by omega) (by omega) hv; omega
  · intro u w hu hw
    have hu1 : 1 ≤ idx D u := by
      by_contra h0
      exact hu (by rw [← ν_idx D u, show idx D u = 0 by omega, D.ν0])
    have hw1 : 1 ≤ idx D w := by
      by_contra h0
      exact hw (by rw [← ν_idx D w, show idx D w = 0 by omega, D.ν0])
    have hul := idx_lt D u
    have hwl := idx_lt D w
    rcases le_total (idx D u) (idx D w) with h | h
    · have hc := (connP D (idx D w - idx D u) (idx D u) hu1 (by omega)).1
      rw [show idx D u + (idx D w - idx D u) = idx D w by omega, ν_idx D, ν_idx D] at hc
      exact hc
    · have hc := (connP D (idx D u - idx D w) (idx D w) hw1 (by omega)).2
      rw [show idx D w + (idx D u - idx D w) = idx D u by omega, ν_idx D, ν_idx D] at hc
      exact hc

theorem bound_abstract [Fintype E] (D : TourData G v₁ k ν ε) (c : E → ℝ) :
    G.oneTreeBound c v₁ ≤ ((∑ i ∈ Finset.range k, c (ε i) : ℝ) : EReal) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by have := D.two_le; omega⟩
  have hcut : ∀ i, (G.ends (ε i) = s(ν 0, ν 1) ∨ G.ends (ε i) = s(ν (m+1), ν 0)) →
      ε i ∈ G.cut {v₁} := by
    have h01 : ν 1 ≠ ν 0 := fun h => by have := D.ν_inj _ _ (by omega) (by omega) h; omega
    have hm0 : ν (m+1) ≠ ν 0 := fun h => by have := D.ν_inj _ _ (by omega) (by omega) h; omega
    intro i hi
    simp only [Graph.cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hi with hi | hi <;> rw [hi, ← D.ν0]
    · exact ⟨⟨ν 0, Sym2.mem_mk_left _ _, rfl⟩, ⟨ν 1, Sym2.mem_mk_right _ _, h01⟩⟩
    · exact ⟨⟨ν 0, Sym2.mem_mk_right _ _, rfl⟩, ⟨ν (m+1), Sym2.mem_mk_left _ _, hm0⟩⟩
  have hA : (⨅ (p : E × E) (_ : p.1 ≠ p.2 ∧ p.1 ∈ G.cut {v₁} ∧ p.2 ∈ G.cut {v₁}),
      ((c p.1 + c p.2 : ℝ) : EReal)) ≤ ((c (ε 0) + c (ε (m+1)) : ℝ) : EReal) := by
    refine iInf₂_le (ε 0, ε (m+1)) ⟨fun h => ?_, hcut 0 (Or.inl ?_), hcut (m+1) (Or.inr ?_)⟩
    · have := D.ε_inj _ _ (by omega) (by omega) h; omega
    · exact D.ends 0 (by omega)
    · exact D.ends_last
  have hB : (⨅ (T : Finset E) (_ : G.IsSpanningTreeDelete v₁ T), ((∑ e ∈ T, c e : ℝ) : EReal))
      ≤ ((∑ e ∈ P (m+2) ε, c e : ℝ) : EReal) := iInf₂_le _ (spanningP D)
  have hsum : ∑ e ∈ P (m+2) ε, c e = ∑ i ∈ Finset.range m, c (ε (i+1)) := by
    rw [P, Finset.sum_image (fun i hi j hj h => D.ε_inj i j (by simp at hi; omega)
      (by simp at hj; omega) h), Finset.sum_Ico_eq_sum_range]
    simp only [show m + 2 - 1 - 1 = m by omega]
    exact Finset.sum_congr rfl (fun i _ => by rw [add_comm])
  unfold Graph.oneTreeBound
  calc _ ≤ ((c (ε 0) + c (ε (m+1)) : ℝ) : EReal) + ((∑ e ∈ P (m+2) ε, c e : ℝ) : EReal) :=
        add_le_add hA hB
    _ = _ := by
        rw [← EReal.coe_add, hsum, Finset.sum_range_succ, Finset.sum_range_succ']
        congr 1; ring

end Abstract

theorem mod_inj {k i j a : ℕ} (hi : i < k) (hj : j < k) (h : (i + a) % k = (j + a) % k) :
    i = j := by
  have := Nat.ModEq.add_right_cancel' a h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem mod_back {k m j : ℕ} (hm : m < k) (hj : j < k) : ((m + k - j) % k + j) % k = m := by
  rw [Nat.mod_add_mod, show m + k - j + j = m + k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hm]

theorem tourData_list [Fintype V] [DecidableEq E]
    (hG : (∀ e : E, ¬ (G.ends e).IsDiag) ∨ 2 ≤ Fintype.card V) (v₁ : V)
    {s : List V} {l : List E} {k : ℕ} (hk : l.length = k) (hs : s.length = k + 1)
    (hlen : 1 ≤ k) (hcl : s[0]'(by omega) = s[k]'(by omega))
    (hends : ∀ i (hi : i < k), G.ends (l[i]'(by omega)) = s(s[i]'(by omega), s[i+1]'(by omega)))
    (hnd : l.Nodup) (hsnd : s.dropLast.Nodup) (hall : ∀ u, u ∈ s) :
    ∃ k ν ε, TourData G v₁ k ν ε ∧ l.toFinset = (Finset.range k).image ε := by
  have memk : ∀ u, ∃ m, ∃ hm : m < k, s[m]'(by omega) = u := by
    intro u
    obtain ⟨m, hm, hmu⟩ := List.getElem_of_mem (hall u)
    by_cases hmk : m < k
    · exact ⟨m, hmk, hmu⟩
    · refine ⟨0, by omega, ?_⟩
      rw [hcl, ← hmu]; exact gidx _ _ _ _ _ (by omega)
  have two : 2 ≤ k := by
    by_contra hk2
    have hall1 : ∀ u, u = s[0]'(by omega) := by
      intro u
      obtain ⟨m, hm, rfl⟩ := memk u
      exact gidx _ _ _ _ _ (by omega)
    rcases hG with hG | hG
    · apply hG (l[0]'(by omega))
      rw [hends 0 (by omega)]
      exact Sym2.mk_isDiag_iff.2 ((hall1 _).trans (hall1 _).symm)
    · have := Fintype.card_le_one_iff.2 (fun a b => (hall1 a).trans (hall1 b).symm)
      omega
  obtain ⟨j, hj, hjv⟩ := memk v₁
  have hkpos : 0 < k := by omega
  have snd : ∀ a b (ha : a < k) (hb : b < k), s[a]'(by omega) = s[b]'(by omega) → a = b := by
    intro a b ha hb h
    have hd : s.dropLast.length = k := by simp [List.length_dropLast]; omega
    exact (List.Nodup.getElem_inj_iff hsnd (i := a) (j := b) (hi := by omega)
      (hj := by omega)).1 (by rw [List.getElem_dropLast, List.getElem_dropLast]; exact h)
  have wrap : ∀ n, s[n % k + 1]'(by have := Nat.mod_lt n hkpos; omega) =
      s[(n + 1) % k]'(by have := Nat.mod_lt (n+1) hkpos; omega) := by
    intro n
    have hr := Nat.mod_lt n hkpos
    have e1 : (n + 1) % k = (n % k + 1) % k := by rw [Nat.mod_add_mod]
    by_cases hlt : n % k + 1 < k
    · exact gidx _ _ _ _ _ (by rw [e1, Nat.mod_eq_of_lt hlt])
    · have e2 : (n + 1) % k = 0 := by rw [e1, show n % k + 1 = k by omega, Nat.mod_self]
      rw [gidx s ((n+1) % k) 0 _ (by omega) e2, hcl]
      exact gidx _ _ _ _ _ (by omega)
  refine ⟨k, fun i => s[(i + j) % k]'(by have := Nat.mod_lt (i+j) hkpos; omega),
    fun i => l[(i + j) % k]'(by have := Nat.mod_lt (i+j) hkpos; omega),
    ⟨two, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b ha hb h
    exact mod_inj ha hb (snd _ _ (Nat.mod_lt _ hkpos) (Nat.mod_lt _ hkpos) h)
  · intro u
    obtain ⟨m, hm, rfl⟩ := memk u
    exact ⟨(m + k - j) % k, Nat.mod_lt _ hkpos, gidx _ _ _ _ _ (mod_back hm hj)⟩
  · intro a b ha hb h
    exact mod_inj ha hb ((List.Nodup.getElem_inj_iff hnd).1 h)
  · intro i hi
    beta_reduce
    rw [hends _ (Nat.mod_lt _ hkpos), wrap]
    simp only [show i + 1 + j = i + j + 1 by omega]
  · beta_reduce
    rw [hends _ (Nat.mod_lt _ hkpos), wrap]
    simp only [show k - 1 + j + 1 = j + k by omega, Nat.add_mod_right, Nat.zero_add]
  · beta_reduce
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hj]
    exact hjv
  · ext x
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
      exact ⟨(m + k - j) % k, Nat.mod_lt _ hkpos, gidx _ _ _ _ _ (mod_back (by omega) hj)⟩
    · rintro ⟨i, -, rfl⟩
      exact List.getElem_mem _

theorem tourData [Fintype V] [DecidableEq E]
    (hG : (∀ e : E, ¬ (G.ends e).IsDiag) ∨ 2 ≤ Fintype.card V)
    (v₁ : V) (T : Finset E) (hT : G.IsTour T) :
    ∃ k ν ε, TourData G v₁ k ν ε ∧ T = (Finset.range k).image ε := by
  obtain ⟨v, p, ⟨hnd, hsnd, hlen⟩, hall, rfl⟩ := hT
  exact tourData_list hG v₁ rfl (support_length p) hlen
    ((support_zero p).trans (support_last p).symm) (walk_ends p) hnd hsnd hall

theorem reduced_sum [Fintype V] [DecidableEq E] {v₁ : V} {k : ℕ} {ν : ℕ → V} {ε : ℕ → E}
    (D : TourData G v₁ k ν ε) (c : E → ℝ) (y : V → ℝ) :
    ∑ i ∈ Finset.range k, G.reducedCost c y (ε i) =
      ∑ i ∈ Finset.range k, c (ε i) - 2 * ∑ v, y v := by
  classical
  have huniv : (Finset.univ : Finset V) = (Finset.range k).image ν := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    exact D.ν_surj u
  have hy : ∑ v, y v = ∑ i ∈ Finset.range k, y (ν i) := by
    rw [huniv, Finset.sum_image (fun i hi j hj h => D.ν_inj i j (by simpa using hi)
      (by simpa using hj) h)]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by have := D.two_le; omega⟩
  have hl : ∀ i, i + 1 < m + 2 → G.reducedCost c y (ε i) = c (ε i) - (y (ν i) + y (ν (i+1))) :=
    fun i hi => by simp [Graph.reducedCost, D.ends i hi]
  have hlast : G.reducedCost c y (ε (m+1)) = c (ε (m+1)) - (y (ν (m+1)) + y (ν 0)) := by
    have := D.ends_last
    simp only [show m + 2 - 1 = m + 1 by omega] at this
    simp [Graph.reducedCost, this]
  have hc : ∑ i ∈ Finset.range (m+2), c (ε i) = ∑ i ∈ Finset.range (m+1), c (ε i) + c (ε (m+1)) :=
    Finset.sum_range_succ _ _
  have hy1 : ∑ i ∈ Finset.range (m+2), y (ν i) =
      ∑ i ∈ Finset.range (m+1), y (ν i) + y (ν (m+1)) := Finset.sum_range_succ _ _
  have hy2 : ∑ i ∈ Finset.range (m+2), y (ν i) =
      ∑ i ∈ Finset.range (m+1), y (ν (i+1)) + y (ν 0) := Finset.sum_range_succ' _ _
  rw [hy, Finset.sum_range_succ, hlast,
    Finset.sum_congr rfl (fun i hi => hl i (by simp at hi; omega)),
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end HKOneTree

open HKOneTree in
theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : CombOpt.HeldKarp.Graph V E) (hG : (∀ e : E, ¬ (G.ends e).IsDiag) ∨ 2 ≤ Fintype.card V)
    (c : E → ℝ) (v₁ : V) (y : V → ℝ) (T : Finset E) (hT : G.IsTour T) :
    G.heldKarpBound c v₁ y ≤ ((∑ e ∈ T, c e : ℝ) : EReal) := by
  obtain ⟨k, ν, ε, D, rfl⟩ := tourData hG v₁ T hT
  rw [Finset.sum_image (fun i hi j hj h => D.ε_inj i j (by simpa using hi) (by simpa using hj) h)]
  unfold Graph.heldKarpBound
  calc _ ≤ ((2 * ∑ v, y v : ℝ) : EReal) +
        ((∑ i ∈ Finset.range k, G.reducedCost c y (ε i) : ℝ) : EReal) :=
        add_le_add le_rfl (bound_abstract D _)
    _ = _ := by rw [← EReal.coe_add, reduced_sum D]; congr 1; ring
