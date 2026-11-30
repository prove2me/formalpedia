-- Prove2me | solution 1 for SPGT.S58a.k4sub_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:37.721334+00:00
-- url     : https://prove2.me/submissions/a2734a23-a494-46ae-b1ff-0c1a0ecc6fd8

import Mathlib
import Definitions.hex_92.hex_70.Def_SPGT_S58a
import Theorems.hex_13.hex_97.Thm_SPGT_S10_appears_of_appearance

open SPGT StrongPerfectGraph.Main SPGT.S58a

theorem S58a_mem_tail_dropLast {α : Type*} (L : List α) (t : ℕ) (h1 : 0 < t)
    (h2 : t + 1 < L.length) : L[t] ∈ L.tail.dropLast := by
  have hlt : t - 1 < L.tail.dropLast.length := by simp; omega
  have := List.getElem_mem hlt
  rw [List.getElem_dropLast, List.getElem_tail] at this
  simpa [Nat.sub_add_cancel h1] using this

theorem S58a_end_of_not_interior {α : Type*} (L : List α) (p q : α) (hp : L.head? = some p)
    (hq : L.getLast? = some q) (t : ℕ) (ht : t < L.length)
    (h : L[t] ∉ L.tail.dropLast) : L[t] = p ∨ L[t] = q := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · left
    rw [List.head?_eq_getElem?] at hp
    simp only [List.getElem?_eq_getElem ht, Option.some.injEq] at hp
    exact hp
  · by_cases hl : t + 1 < L.length
    · exact absurd (S58a_mem_tail_dropLast L t hpos hl) h
    · right
      have ht' : t = L.length - 1 := by omega
      rw [List.getLast?_eq_getElem?] at hq
      subst ht'
      simp only [List.getElem?_eq_getElem ht, Option.some.injEq] at hq
      exact hq

theorem S58a_pair_eq {α : Type*} (y1 y2 p q : α) (hne : y1 ≠ y2) (h1 : y1 = p ∨ y1 = q)
    (h2 : y2 = p ∨ y2 = q) : s(y1, y2) = s(p, q) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

theorem S58a_ends_eq {α : Type*} (L M : List α) (p q p' q' : α)
    (hp : L.head? = some p) (hq : L.getLast? = some q)
    (hp' : M.head? = some p') (hq' : M.getLast? = some q')
    (hLM : ∀ z ∈ L.tail.dropLast, z ∉ M) (hML : ∀ z ∈ M.tail.dropLast, z ∉ L)
    (t r : ℕ) (ht : t + 1 < L.length) (hr : r + 1 < M.length) (hne : L[t] ≠ L[t+1])
    (hf : s(L[t], L[t+1]) = s(M[r], M[r+1])) : s(p, q) = s(p', q') := by
  -- every endpoint of the edge is an end of L and an end of M
  have key : ∀ y, y ∈ s(L[t], L[t+1]) → (y = p ∨ y = q) ∧ (y = p' ∨ y = q') := by
    intro y hy
    have hyM := hy
    rw [hf] at hyM
    constructor
    · rcases Sym2.mem_iff.mp hy with rfl | rfl
      · refine S58a_end_of_not_interior L p q hp hq t (by omega) ?_
        intro hin
        rcases Sym2.mem_iff.mp hyM with h | h
        · exact hLM _ hin (h ▸ List.getElem_mem _)
        · exact hLM _ hin (h ▸ List.getElem_mem _)
      · refine S58a_end_of_not_interior L p q hp hq (t+1) ht ?_
        intro hin
        rcases Sym2.mem_iff.mp hyM with h | h
        · exact hLM _ hin (h ▸ List.getElem_mem _)
        · exact hLM _ hin (h ▸ List.getElem_mem _)
    · have hyL : y ∈ L := by
        rcases Sym2.mem_iff.mp hy with rfl | rfl <;> exact List.getElem_mem _
      rcases Sym2.mem_iff.mp hyM with rfl | rfl
      · exact S58a_end_of_not_interior M p' q' hp' hq' r (by omega) (fun hin => hML _ hin hyL)
      · exact S58a_end_of_not_interior M p' q' hp' hq' (r+1) hr (fun hin => hML _ hin hyL)
  have k1 := key (L[t]) (Sym2.mem_mk_left _ _)
  have k2 := key (L[t+1]) (Sym2.mem_mk_right _ _)
  rw [← S58a_pair_eq _ _ p q hne k1.1 k2.1, ← S58a_pair_eq _ _ p' q' hne k1.2 k2.2]

namespace S58aBr
variable {W V : Type*}

def catR (R : W → W → List V) (L : List W) : List V := (List.zipWith R L L.tail).flatten

theorem catR_cons2 (R : W → W → List V) (a b : W) (l : List W) :
    catR R (a :: b :: l) = R a b ++ catR R (b :: l) := by
  simp [catR]

theorem mem_catR (R : W → W → List V) (L : List W) (y : V) :
    y ∈ catR R L ↔ ∃ t, ∃ h : t + 1 < L.length, y ∈ R L[t] L[t+1] := by
  rw [catR, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hy⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    simp only [List.length_zipWith, List.length_tail] at hi
    simp only [List.getElem_zipWith, List.getElem_tail] at hy
    exact ⟨i, by omega, hy⟩
  · rintro ⟨t, ht, hy⟩
    refine ⟨_, List.mem_iff_getElem.mpr ⟨t, by simp; omega, rfl⟩, ?_⟩
    simpa [List.getElem_zipWith, List.getElem_tail] using hy

theorem zipWith_reverse (f : W → W → List V) (L : List W) :
    List.zipWith f L.reverse L.reverse.tail =
      (List.zipWith (fun x y => f y x) L L.tail).reverse := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_zipWith, List.getElem_reverse, List.getElem_tail, List.length_reverse,
      List.length_zipWith, List.length_tail] at h1 h2 ⊢
    congr 1 <;> congr 1 <;> omega

theorem catR_reverse (R : W → W → List V) (L : List W)
    (h : ∀ t (ht : t + 1 < L.length), R L[t+1] L[t] = (R L[t] L[t+1]).reverse) :
    catR R L.reverse = (catR R L).reverse := by
  simp only [catR, zipWith_reverse, List.reverse_flatten]
  congr 2
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_tail]
    simp only [List.length_zipWith, List.length_tail] at h1
    exact h n (by omega)

theorem length_catR (R : W → W → List V) (L : List W) :
    (catR R L).length = trackLen (fun x y => (R x y).length) L := by
  simp only [catR, List.length_flatten, trackLen]
  congr 1
  rw [List.map_zipWith]


theorem ip_append {G : SimpleGraph V} {l1 l2 : List V} (h1 : IsInducedPath G l1)
    (h2 : IsInducedPath G l2) (hd : ∀ x ∈ l1, x ∉ l2)
    (hc : ∀ x ∈ l1, ∀ y ∈ l2, (G.Adj x y ↔ (l1.getLast? = some x ∧ l2.head? = some y))) :
    IsInducedPath G (l1 ++ l2) := by
  obtain ⟨n1, d1, a1⟩ := h1
  obtain ⟨n2, d2, a2⟩ := h2
  have p1 : 0 < l1.length := List.length_pos_iff.mpr n1
  refine ⟨by simp [n1], List.nodup_append.mpr ⟨d1, d2, fun x hx y hy hxy => hd x hx (hxy ▸ hy)⟩, ?_⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩
  simp only [List.length_append] at hi hj
  simp only [List.get_eq_getElem]
  have last_iff : ∀ t (ht : t < l1.length), l1.getLast? = some l1[t] ↔ t = l1.length - 1 := by
    intro t ht
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj]
    exact ⟨fun h => (d1.getElem_inj_iff.mp h).symm, fun h => by subst h; rfl⟩
  have head_iff : ∀ t (ht : t < l2.length), l2.head? = some l2[t] ↔ t = 0 := by
    intro t ht
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj]
    exact ⟨fun h => (d2.getElem_inj_iff.mp h).symm, fun h => by subst h; rfl⟩
  by_cases ci : i < l1.length <;> by_cases cj : j < l1.length
  · rw [List.getElem_append_left ci, List.getElem_append_left cj]
    have := a1 ⟨i, ci⟩ ⟨j, cj⟩
    simp only [List.get_eq_getElem] at this
    exact this
  · rw [List.getElem_append_left ci, List.getElem_append_right (by omega)]
    rw [hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff i ci, head_iff _ (by omega)]
    omega
  · rw [List.getElem_append_right (by omega), List.getElem_append_left cj, G.adj_comm]
    rw [hc _ (List.getElem_mem _) _ (List.getElem_mem _), last_iff j cj, head_iff _ (by omega)]
    omega
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have := a2 ⟨i - l1.length, by omega⟩ ⟨j - l1.length, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega

/-- concatenating the rungs along a track of `J` gives an induced path of `G` -/
theorem catR_ip {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) :
    ∀ (l : List W) (a b : W), (a :: b :: l).Nodup → (a :: b :: l).IsChain J.Adj →
      IsInducedPath G (catR R (a :: b :: l)) ∧ (catR R (a :: b :: l)).head? = (R a b).head? := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hR
  intro l
  induction l with
  | nil =>
    intro a b _ hch
    have hab : J.Adj a b := by simpa using hch
    have : catR R [a, b] = R a b := by simp [catR]
    rw [this]; exact ⟨(h1 a b hab).1, rfl⟩
  | cons c l ih =>
    intro a b hnd hch
    have hab : J.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch' := (List.isChain_cons_cons.mp hch).2
    have hnd' : (b :: c :: l).Nodup := (List.nodup_cons.mp hnd).2
    obtain ⟨ihp, ihh⟩ := ih b c hnd' hch'
    have ha : a ∉ b :: c :: l := (List.nodup_cons.mp hnd).1
    have hb : b ∉ c :: l := (List.nodup_cons.mp hnd').1
    rw [catR_cons2]
    refine ⟨ip_append (h1 a b hab).1 ihp ?_ ?_, ?_⟩
    · intro y hy hy'
      obtain ⟨t, ht, hyt⟩ := (mem_catR R _ y).mp hy'
      have hadj : J.Adj (b :: c :: l)[t] (b :: c :: l)[t+1] := List.isChain_iff_getElem.mp hch' t ht
      refine h2 a b _ _ hab hadj ?_ y hy hyt
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · have := List.getElem_mem (l := b :: c :: l) (n := t) (by omega)
        rw [← h] at this; exact ha this
      · have := List.getElem_mem (l := b :: c :: l) (n := t + 1) ht
        rw [← h] at this; exact ha this
    · intro y hy z hz
      obtain ⟨t, ht, hzt⟩ := (mem_catR R _ z).mp hz
      have hadj : J.Adj (b :: c :: l)[t] (b :: c :: l)[t+1] := List.isChain_iff_getElem.mp hch' t ht
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · have hbc : J.Adj b c := by simpa using hadj
        have hac : a ≠ c := fun h => ha (by simp [h])
        have hy' : y ∈ R b a := by rw [(h1 a b hab).2]; exact List.mem_reverse.mpr hy
        rw [h4 b a c hab.symm hbc hac y hy' z (by simpa using hzt), ihh, (h1 a b hab).2,
          List.head?_reverse]
        try simp
      · have hx1 : (b :: c :: l)[t] ∈ c :: l := by
          have : (b :: c :: l)[t] = (c :: l)[t-1]'(by simp at ht ⊢; omega) := by
            rw [List.getElem_cons]; simp [Nat.ne_of_gt htp]
          rw [this]; exact List.getElem_mem _
        have hx2 : (b :: c :: l)[t+1] ∈ c :: l := by
          have : (b :: c :: l)[t+1] = (c :: l)[t]'(by simp at ht ⊢; omega) := by simp
          rw [this]; exact List.getElem_mem _
        have hna : ∀ x ∈ c :: l, x ≠ a := fun x hx h => ha (h ▸ List.mem_cons_of_mem _ hx)
        have hnb : ∀ x ∈ c :: l, x ≠ b := fun x hx h => hb (h ▸ hx)
        constructor
        · intro hyz
          exact absurd hyz (h3 a b _ _ hab hadj (Ne.symm (hna _ hx1)) (Ne.symm (hna _ hx2))
            (Ne.symm (hnb _ hx1)) (Ne.symm (hnb _ hx2)) y hy z hzt)
        · rintro ⟨-, hzh⟩
          rw [ihh] at hzh
          have hbc : J.Adj b c := (List.isChain_cons_cons.mp hch').1
          have hzbc : z ∈ R b c := List.mem_of_mem_head? hzh
          refine (h2 b c _ _ hbc hadj ?_ z hzbc hzt).elim
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
          · exact hnb _ hx1 h.symm
          · exact hnb _ hx2 h.symm
    · exact List.head?_append_of_ne_nil _ (h1 a b hab).1.1

/-- parity of a weighted track length -/
theorem trackLen_parity {J : SimpleGraph W} (ℓ : W → W → ℕ) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2)) :
    ∀ (l : List W) (a : W), (a :: l).IsChain J.Adj →
      ((trackLen ℓ (a :: l) : ℕ) : ZMod 2) = col a + col ((a :: l).getLast (by simp)) := by
  intro l
  induction l with
  | nil =>
    intro a _
    simp only [List.getLast_singleton]
    rw [show col a + col a = 2 * col a by ring, show (2 : ZMod 2) = 0 from rfl]
    simp [trackLen]
  | cons b l ih =>
    intro a hch
    have hab : J.Adj a b := (List.isChain_cons_cons.mp hch).1
    have := ih b (List.isChain_cons_cons.mp hch).2
    have e : trackLen ℓ (a :: b :: l) = ℓ a b + trackLen ℓ (b :: l) := by
      simp [trackLen]
    rw [e, Nat.cast_add, this, ← hcol a b hab, List.getLast_cons (List.cons_ne_nil b l)]
    have h2 : col b + col b = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    linear_combination h2


theorem mem_end {L : List W} {p q z : W} (hp : L.head? = some p) (hq : L.getLast? = some q)
    (hz : z ∈ L) (hn : z ∉ L.tail.dropLast) : z = p ∨ z = q := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
  exact S58a_end_of_not_interior L p q hp hq t ht hn

theorem k4_common {J : SimpleGraph W} {φ : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hK : IsK4Sub J φ T) {u v w x : Fin 4} (huv : u ≠ v) (hwx : w ≠ x) (hne : s(u, v) ≠ s(w, x))
    {z : W} (h1 : z ∈ T u v) (h2 : z ∈ T w x) :
    (z = φ u ∨ z = φ v) ∧ (z = φ w ∨ z = φ x) := by
  obtain ⟨-, hT, hd⟩ := hK
  obtain ⟨-, hp, hq, -⟩ := hT u v huv
  obtain ⟨-, hp', hq', -⟩ := hT w x hwx
  exact ⟨mem_end hp hq h1 (fun hi => hd u v w x huv hwx hne z hi h2),
    mem_end hp' hq' h2 (fun hi => hd w x u v hwx huv (Ne.symm hne) z hi h1)⟩

theorem track_shape {J : SimpleGraph W} {φ : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
    (hK : IsK4Sub J φ T) {u v : Fin 4} (huv : u ≠ v) :
    ∃ a b l, T u v = a :: b :: l ∧ a = φ u := by
  obtain ⟨hφ, hT, -⟩ := hK
  obtain ⟨⟨hne, -, -⟩, hp, hq, -⟩ := hT u v huv
  match h : T u v with
  | [] => exact absurd h hne
  | [a] =>
    rw [h] at hp hq; simp at hp hq
    exact absurd (hφ (hp.symm.trans hq)) huv
  | a :: b :: l =>
    rw [h] at hp; simp at hp
    exact ⟨a, b, l, rfl, hp⟩

end S58aBr

open S58aBr in
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V) (hR : IsAppearance J G R)
    (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W) (hK : IsK4Sub J φ T)
    (hnd : ¬ IsDegenK4Sub (fun x y => (R x y).length) T) : AppearsK4Nondegenerate G := by
  have hR' := hR
  obtain ⟨h1, h2, h3, h4, col, hcol⟩ := hR'
  have hK' := hK
  obtain ⟨hφ, hT, hd⟩ := hK'
  let P : Fin 4 → Fin 4 → List V := fun i j => catR R (T i j)
  -- basic facts about tracks
  have hadjT : ∀ u v, u ≠ v → ∀ t (ht : t + 1 < (T u v).length),
      J.Adj (T u v)[t] (T u v)[t+1] := fun u v huv t ht =>
    List.isChain_iff_getElem.mp (hT u v huv).1.2.2 t ht
  have hlen2 : ∀ u v, u ≠ v → 1 < (T u v).length := by
    intro u v huv
    obtain ⟨a, b, l, he, -⟩ := track_shape hK huv; simp [he]
  have hipT : ∀ u v, u ≠ v → ∀ hl : 1 < (T u v).length, IsInducedPath G (P u v) ∧
      (P u v).head? = (R (T u v)[0] (T u v)[1]).head? := by
    intro u v huv hl
    obtain ⟨a, b, l, he, -⟩ := track_shape hK huv
    have hnd' := (hT u v huv).1.2.1
    have hch := (hT u v huv).1.2.2
    simp only [P]
    rw [he] at hnd' hch
    have := catR_ip hR l a b hnd' hch
    simp only [he]
    exact this
  have hrev : ∀ u v, u ≠ v → P v u = (P u v).reverse := by
    intro u v huv
    simp only [P]
    rw [(hT u v huv).2.2.2.1]
    apply catR_reverse
    intro t ht
    exact (h1 _ _ (hadjT u v huv t ht)).2
  -- edge-disjointness of distinct tracks
  have hedge : ∀ u v w x, u ≠ v → w ≠ x → s(u, v) ≠ s(w, x) →
      ∀ t (ht : t + 1 < (T u v).length) r (hr : r + 1 < (T w x).length),
      s((T u v)[t], (T u v)[t+1]) ≠ s((T w x)[r], (T w x)[r+1]) := by
    intro u v w x huv hwx hne t ht r hr heq
    obtain ⟨-, hp, hq, -⟩ := hT u v huv
    obtain ⟨-, hp', hq', -⟩ := hT w x hwx
    have := S58a_ends_eq (T u v) (T w x) _ _ _ _ hp hq hp' hq'
      (hd u v w x huv hwx hne) (hd w x u v hwx huv (Ne.symm hne)) t r ht hr
      (hadjT u v huv t ht).ne heq
    apply hne
    rw [← Sym2.map_mk, ← Sym2.map_mk] at this
    exact Sym2.map.injective hφ this
  have hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P := by
    refine ⟨fun u v huv => ⟨(hipT u v huv (hlen2 u v huv)).1, hrev u v huv⟩, ?_, ?_, ?_, ?_⟩
    · intro u v w x huv hwx hne y hy hy'
      obtain ⟨t, ht, hyt⟩ := (mem_catR R _ y).mp hy
      obtain ⟨r, hr, hyr⟩ := (mem_catR R _ y).mp hy'
      exact h2 _ _ _ _ (hadjT u v huv t ht) (hadjT w x hwx r hr)
        (hedge u v w x huv hwx hne t ht r hr) y hyt hyr
    · intro u v w x huv hwx huw hux hvw hvx y hy z hz
      obtain ⟨t, ht, hyt⟩ := (mem_catR R _ y).mp hy
      obtain ⟨r, hr, hzr⟩ := (mem_catR R _ z).mp hz
      have hne : s(u, v) ≠ s(w, x) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact huw h
        · exact hux h
      have nocommon : ∀ a ∈ T u v, a ∉ T w x := by
        intro a ha ha'
        obtain ⟨c1, c2⟩ := k4_common hK huv hwx hne ha ha'
        rcases c1 with rfl | rfl <;> rcases c2 with h | h
        · exact huw (hφ h)
        · exact hux (hφ h)
        · exact hvw (hφ h)
        · exact hvx (hφ h)
      have m1 := List.getElem_mem (l := T u v) (n := t) (by omega)
      have m2 := List.getElem_mem (l := T u v) (n := t + 1) ht
      have m3 := List.getElem_mem (l := T w x) (n := r) (by omega)
      have m4 := List.getElem_mem (l := T w x) (n := r + 1) hr
      exact h3 _ _ _ _ (hadjT u v huv t ht) (hadjT w x hwx r hr)
        (fun h => nocommon _ m1 (h ▸ m3)) (fun h => nocommon _ m1 (h ▸ m4))
        (fun h => nocommon _ m2 (h ▸ m3)) (fun h => nocommon _ m2 (h ▸ m4)) y hyt z hzr
    · intro u v w huv huw hvw y hy z hz
      obtain ⟨t, ht, hyt⟩ := (mem_catR R _ y).mp hy
      obtain ⟨r, hr, hzr⟩ := (mem_catR R _ z).mp hz
      have huv' : u ≠ v := huv.ne
      have huw' : u ≠ w := huw.ne
      have hne : s(u, v) ≠ s(u, w) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hvw h
        · exact huw' h
      -- common vertices of the two tracks are only φ u
      have common : ∀ a ∈ T u v, a ∈ T u w → a = φ u := by
        intro a ha ha'
        obtain ⟨c1, c2⟩ := k4_common hK huv' huw' hne ha ha'
        rcases c1 with h | h
        · exact h
        · rcases c2 with h' | h'
          · exact h'
          · exact absurd (hφ (h.symm.trans h')) hvw
      obtain ⟨a, b, l, he, ha⟩ := track_shape hK huv'
      obtain ⟨a', b', l', he', ha'⟩ := track_shape hK huw'
      have hnd1 := (hT u v huv').1.2.1
      have hnd2 := (hT u w huw').1.2.1
      have h0 : (T u v)[0]'(by omega) = φ u := by simp [he, ha]
      have h0' : (T u w)[0]'(by omega) = φ u := by simp [he', ha']
      -- vertices of an edge not at position 0 avoid φ u
      have off1 : ∀ s (hs : s < (T u v).length), s ≠ 0 → (T u v)[s] ≠ φ u := by
        intro s hs hs0 h
        rw [← h0] at h
        exact hs0 ((hnd1.getElem_inj_iff).mp h)
      have off2 : ∀ s (hs : s < (T u w).length), s ≠ 0 → (T u w)[s] ≠ φ u := by
        intro s hs hs0 h
        rw [← h0'] at h
        exact hs0 ((hnd2.getElem_inj_iff).mp h)
      rw [(hipT u v huv' (hlen2 u v huv')).2, (hipT u w huw' (hlen2 u w huw')).2]
      by_cases ht0 : t = 0
      · by_cases hr0 : r = 0
        · subst ht0; subst hr0
          have hb : (T u v)[1] ≠ (T u w)[1] := by
            intro h
            have := common _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _)
            exact off1 1 ht one_ne_zero this
          have := h4 (φ u) (T u v)[1] (T u w)[1] (by rw [← h0]; exact hadjT u v huv' 0 ht)
            (by rw [← h0']; exact hadjT u w huw' 0 hr) hb y (by rw [← h0]; exact hyt) z
            (by rw [← h0']; exact hzr)
          rw [this]
          simp only [h0, h0']
        · -- z lies on an edge of T u w away from φ u
          have hz0 : ∀ s (hs : s < (T u w).length), s = r ∨ s = r + 1 →
              (T u w)[s] ∉ T u v := by
            intro s hs hsr hm
            exact off2 s hs (by omega) (common _ hm (List.getElem_mem _))
          constructor
          · intro hyz
            refine absurd hyz (h3 _ _ _ _ (hadjT u v huv' t ht) (hadjT u w huw' r hr) ?_ ?_ ?_ ?_
              y hyt z hzr)
            · exact fun h => hz0 r (by omega) (Or.inl rfl) (h ▸ List.getElem_mem _)
            · exact fun h => hz0 (r+1) hr (Or.inr rfl) (h ▸ List.getElem_mem _)
            · exact fun h => hz0 r (by omega) (Or.inl rfl) (h ▸ List.getElem_mem _)
            · exact fun h => hz0 (r+1) hr (Or.inr rfl) (h ▸ List.getElem_mem _)
          · rintro ⟨-, hzh⟩
            exfalso
            have hz1 : z ∈ R (T u w)[0] (T u w)[1] := List.mem_of_mem_head? hzh
            refine h2 _ _ _ _ (hadjT u w huw' 0 (by omega)) (hadjT u w huw' r hr) ?_ z hz1 hzr
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h, -⟩
            · exact hr0 ((hnd2.getElem_inj_iff).mp h).symm
            · have := (hnd2.getElem_inj_iff).mp h; omega
      · have hy0 : ∀ s (hs : s < (T u v).length), s = t ∨ s = t + 1 →
            (T u v)[s] ∉ T u w := by
          intro s hs hsr hm
          exact off1 s hs (by omega) (common _ (List.getElem_mem _) hm)
        constructor
        · intro hyz
          refine absurd hyz (h3 _ _ _ _ (hadjT u v huv' t ht) (hadjT u w huw' r hr) ?_ ?_ ?_ ?_
            y hyt z hzr)
          · exact fun h => hy0 t (by omega) (Or.inl rfl) (by rw [h]; exact List.getElem_mem _)
          · exact fun h => hy0 t (by omega) (Or.inl rfl) (by rw [h]; exact List.getElem_mem _)
          · exact fun h => hy0 (t+1) ht (Or.inr rfl) (by rw [h]; exact List.getElem_mem _)
          · exact fun h => hy0 (t+1) ht (Or.inr rfl) (by rw [h]; exact List.getElem_mem _)
        · rintro ⟨hyh, -⟩
          exfalso
          have hy1 : y ∈ R (T u v)[0] (T u v)[1] := List.mem_of_mem_head? hyh
          refine h2 _ _ _ _ (hadjT u v huv' 0 (by omega)) (hadjT u v huv' t ht) ?_ y hy1 hyt
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h, -⟩
          · exact ht0 ((hnd1.getElem_inj_iff).mp h).symm
          · have := (hnd1.getElem_inj_iff).mp h; omega
    · refine ⟨fun i => col (φ i), fun u v huv => ?_⟩
      obtain ⟨a, b, l, he, ha⟩ := track_shape hK huv.ne
      have hch := (hT u v huv.ne).1.2.2
      have hq := (hT u v huv.ne).2.2.1
      simp only [P]
      rw [length_catR]
      rw [he] at hch hq ⊢
      rw [trackLen_parity (J := J) _ col hcol (b :: l) a hch, ha]
      congr 2
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hq
      have := Option.some_inj.mp hq
      simp only [List.getLast_cons_cons] at this ⊢
      exact this.symm
  refine (SPGT.S10.appears_of_appearance G P hP).2 ?_
  rintro (⟨-, a, b, c, d, hab, hac, had, hbc, hbd, hcd, l1, l2, l3, l4⟩ | ⟨hK4, -⟩)
  · apply hnd
    simp only [P, length_catR] at l1 l2 l3 l4
    exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, l1, l2, l3, l4⟩
  · exact hK4 ⟨SimpleGraph.Iso.refl⟩
