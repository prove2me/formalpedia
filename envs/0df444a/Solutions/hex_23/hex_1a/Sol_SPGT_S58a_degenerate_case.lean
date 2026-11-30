-- Prove2me | solution 1 for SPGT.S58a.degenerate_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:17:42.826516+00:00
-- url     : https://prove2.me/submissions/4432c41e-ff95-4cc9-af11-4814840d704f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_92.hex_70.Def_SPGT_S58a

open SPGT StrongPerfectGraph.Main SPGT.S58a

namespace S58aLib
variable {W : Type*}


theorem mem_tail_dropLast (L : List W) (t : ℕ) (h1 : 0 < t)
    (h2 : t + 1 < L.length) : L[t] ∈ L.tail.dropLast := by
  have hlt : t - 1 < L.tail.dropLast.length := by simp; omega
  have := List.getElem_mem hlt
  rw [List.getElem_dropLast, List.getElem_tail] at this
  simpa [Nat.sub_add_cancel h1] using this

theorem mem_interior_iff {L : List W} {z : W} :
    z ∈ L.tail.dropLast ↔ ∃ t, ∃ h : t + 1 < L.length, 0 < t ∧ L[t] = z := by
  constructor
  · intro hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    simp only [List.length_dropLast, List.length_tail] at hk
    refine ⟨k+1, by omega, by omega, ?_⟩
    simp [List.getElem_dropLast, List.getElem_tail]
  · rintro ⟨t, ht, h0, rfl⟩
    exact mem_tail_dropLast L t h0 ht

/-- a nodup list walk from reachability in an induced subgraph -/
theorem list_of_reach {G : SimpleGraph W} {X : Set W} {u v : X}
    (h : (G.induce X).Reachable u v) :
    ∃ S : List W, S.head? = some u.1 ∧ S.getLast? = some v.1 ∧ S.Nodup ∧ S.IsChain G.Adj ∧
      ∀ x ∈ S, x ∈ X := by
  classical
  obtain ⟨p⟩ := h
  let q := p.toPath
  refine ⟨q.1.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.head_support]; rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]; rfl
  · exact (List.nodup_map_iff Subtype.val_injective).mpr q.2.support_nodup
  · have := q.1.isChain_adj_support
    rw [List.isChain_map]
    exact this.imp (fun a b h => by simpa using h)
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.2

/-- shortest connection: from a nodup walk from `A` to `B` extract a path with interior outside `A ∪ B` -/
theorem first_hit {G : SimpleGraph W} (X A B : Set W) :
    ∀ (n : ℕ) (S : List W) (a b : W), S.length = n → S.head? = some a → S.getLast? = some b →
      a ∈ A → b ∈ B → S.Nodup → S.IsChain G.Adj → (∀ x ∈ S, x ∈ X) →
      ∃ S' : List W, ∃ a' b' : W, S'.head? = some a' ∧ S'.getLast? = some b' ∧ a' ∈ A ∧ b' ∈ B ∧
        S'.Nodup ∧ S'.IsChain G.Adj ∧ (∀ x ∈ S', x ∈ X) ∧ (∀ x ∈ S', x ∈ S) ∧
        ∀ z ∈ S'.tail.dropLast, z ∉ A ∧ z ∉ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S a b hlen hh hl ha hb hnd hc hX
  have hpos : 0 < S.length := by
    cases S with
    | nil => simp at hh
    | cons _ _ => simp
  by_cases hA : ∃ t, ∃ h : t + 1 < S.length, 0 < t ∧ S[t] ∈ A
  · obtain ⟨t, ht, h0, hta⟩ := hA
    obtain ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (S.drop t).length (by simp; omega) (S.drop t) S[t] b rfl
        (by rw [List.head?_drop, List.getElem?_eq_getElem (by omega)])
        (by rw [List.getLast?_drop, if_neg (by omega), hl]) hta hb
        (hnd.sublist (List.drop_sublist _ _)) (hc.drop t)
        (fun x hx => hX x (List.mem_of_mem_drop hx))
    exact ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, fun x hx => List.mem_of_mem_drop (h8 x hx), h9⟩
  by_cases hB : ∃ t, ∃ h : t + 1 < S.length, 0 < t ∧ S[t] ∈ B
  · obtain ⟨t, ht, h0, htb⟩ := hB
    obtain ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih (S.take (t+1)).length (by simp; omega) (S.take (t+1)) a S[t] rfl
        (by rw [List.head?_take, if_neg (by omega), hh])
        (by rw [List.getLast?_take, if_neg (by omega)]; simp [List.getElem?_eq_getElem (show t < S.length by omega)])
        ha htb
        (hnd.sublist (List.take_sublist _ _)) (hc.take _)
        (fun x hx => hX x (List.mem_of_mem_take hx))
    exact ⟨S', a', b', h1, h2, h3, h4, h5, h6, h7, fun x hx => List.mem_of_mem_take (h8 x hx), h9⟩
  refine ⟨S, a, b, hh, hl, ha, hb, hnd, hc, hX, fun x hx => hx, fun z hz => ?_⟩
  obtain ⟨t, ht, h0, rfl⟩ := mem_interior_iff.mp hz
  exact ⟨fun h => hA ⟨t, ht, h0, h⟩, fun h => hB ⟨t, ht, h0, h⟩⟩



theorem interior_reverse (L : List W) : L.reverse.tail.dropLast = L.tail.dropLast.reverse := by
  rw [List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]

theorem mem_trichotomy {L : List W} {z : W} (hz : z ∈ L) :
    L.head? = some z ∨ L.getLast? = some z ∨ z ∈ L.tail.dropLast := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · left; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ht]
  · by_cases h1 : t + 1 < L.length
    · right; right
      have hlt : t - 1 < L.tail.dropLast.length := by simp; omega
      have := List.getElem_mem hlt
      rw [List.getElem_dropLast, List.getElem_tail] at this
      simpa [Nat.sub_add_cancel h0] using this
    · right; left
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 2; omega

theorem isTrackIn_reverse {J : SimpleGraph W} {L : List W} (h : IsTrackIn J L) :
    IsTrackIn J L.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, List.nodup_reverse.mpr h2, ?_⟩
  rw [List.isChain_reverse]
  exact h3.imp (fun a b h => h.symm)

theorem mkK4 {J : SimpleGraph W} (x : Fin 4 → W) (t : Fin 4 → Fin 4 → List W)
    (hx : Function.Injective x)
    (htr : ∀ i j : Fin 4, i < j → IsTrackIn J (t i j) ∧ (t i j).head? = some (x i) ∧
      (t i j).getLast? = some (x j))
    (hint : ∀ i j : Fin 4, i < j → ∀ z ∈ (t i j).tail.dropLast, ∀ k, z ≠ x k)
    (hdis : ∀ i j k l : Fin 4, i < j → k < l → (i ≠ k ∨ j ≠ l) →
      ∀ z ∈ (t i j).tail.dropLast, z ∉ (t k l).tail.dropLast) :
    IsK4Sub J x (fun i j => if i < j then t i j else (t j i).reverse) := by
  set T : Fin 4 → Fin 4 → List W := fun i j => if i < j then t i j else (t j i).reverse with hT
  have norm : ∀ u v : Fin 4, u ≠ v → ∃ i j, i < j ∧ s(u, v) = s(i, j) ∧
      (∀ z, z ∈ T u v ↔ z ∈ t i j) ∧
      (∀ z, z ∈ (T u v).tail.dropLast ↔ z ∈ (t i j).tail.dropLast) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · refine ⟨u, v, h, rfl, fun z => ?_, fun z => ?_⟩ <;> simp [T, h]
    · refine ⟨v, u, h, Sym2.eq_swap, fun z => ?_, fun z => ?_⟩
      · simp [T, not_lt.mpr h.le]
      · simp only [T, if_neg (not_lt.mpr h.le), interior_reverse, List.mem_reverse]
  refine ⟨hx, fun u v huv => ?_, fun u v w y huv hwy hne z hz hz' => ?_⟩
  · rcases lt_or_gt_of_ne huv with h | h
    · have e1 : T u v = t u v := by simp [T, h]
      have e2 : T v u = (t u v).reverse := by simp [T, not_lt.mpr h.le]
      obtain ⟨h1, h2, h3⟩ := htr u v h
      refine ⟨by rw [e1]; exact h1, by rw [e1]; exact h2, by rw [e1]; exact h3,
        by rw [e1, e2], ?_⟩
      rw [e1]; rintro z hz ⟨k, rfl⟩; exact hint u v h _ hz k rfl
    · have e1 : T u v = (t v u).reverse := by simp [T, not_lt.mpr h.le]
      have e2 : T v u = t v u := by simp [T, h]
      obtain ⟨h1, h2, h3⟩ := htr v u h
      refine ⟨by rw [e1]; exact isTrackIn_reverse h1, by rw [e1, List.head?_reverse]; exact h3,
        by rw [e1, List.getLast?_reverse]; exact h2, by rw [e1, e2, List.reverse_reverse], ?_⟩
      rw [e1, interior_reverse]; rintro z hz ⟨k, rfl⟩
      exact hint v u h _ (List.mem_reverse.mp hz) k rfl
  · obtain ⟨i, j, hij, e, m1, i1⟩ := norm u v huv
    obtain ⟨k, l, hkl, e', m2, i2⟩ := norm w y hwy
    have hz1 := (i1 z).mp hz
    have hz2 := (m2 z).mp hz'
    have hpair : i ≠ k ∨ j ≠ l := by
      by_contra hc; push Not at hc; obtain ⟨rfl, rfl⟩ := hc; exact hne (e.trans e'.symm)
    rcases mem_trichotomy hz2 with h | h | h
    · rw [(htr k l hkl).2.1] at h; exact hint i j hij z hz1 k (Option.some_inj.mp h).symm
    · rw [(htr k l hkl).2.2] at h; exact hint i j hij z hz1 l (Option.some_inj.mp h).symm
    · exact hdis i j k l hij hkl hpair z hz1 h

theorem mkK4pos {J : SimpleGraph W} (pos : W → ℕ) (x : Fin 4 → W) (t : Fin 4 → Fin 4 → List W)
    (lo hi : Fin 4 → Fin 4 → ℕ) (hx : Function.Injective x)
    (htr : ∀ i j : Fin 4, i < j → IsTrackIn J (t i j) ∧ (t i j).head? = some (x i) ∧
      (t i j).getLast? = some (x j))
    (hI : ∀ i j : Fin 4, i < j → ∀ z ∈ (t i j).tail.dropLast, lo i j < pos z ∧ pos z < hi i j)
    (hX : ∀ i j k : Fin 4, i < j → ¬ (lo i j < pos (x k) ∧ pos (x k) < hi i j))
    (hD : ∀ i j k l : Fin 4, i < j → k < l → (i ≠ k ∨ j ≠ l) → ∀ n : ℕ,
      ¬ (lo i j < n ∧ n < hi i j ∧ lo k l < n ∧ n < hi k l)) :
    IsK4Sub J x (fun i j => if i < j then t i j else (t j i).reverse) := by
  refine mkK4 x t hx htr (fun i j hij z hz k hzk => ?_) (fun i j k l hij hkl hne z h1 h2 => ?_)
  · have := hI i j hij z hz; rw [hzk] at this; exact hX i j k hij this
  · have a1 := hI i j hij z h1; have a2 := hI k l hkl z h2
    exact hD i j k l hij hkl hne (pos z) ⟨a1.1, a1.2, a2.1, a2.2⟩

/-- in a degenerate subdivision, the four short tracks form one of the three 4-cycles of `K₄` -/
theorem degen_cases (f : Fin 4 → Fin 4 → Prop) (hf : ∀ i j, f i j → f j i)
    (h : ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      f a b ∧ f b c ∧ f c d ∧ f d a) :
    (f 0 1 ∧ f 1 2 ∧ f 2 3 ∧ f 0 3) ∨ (f 0 1 ∧ f 1 3 ∧ f 2 3 ∧ f 0 2) ∨
      (f 0 2 ∧ f 1 2 ∧ f 1 3 ∧ f 0 3) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ := h
  have s1 := hf _ _ h1; have s2 := hf _ _ h2; have s3 := hf _ _ h3; have s4 := hf _ _ h4
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp at hab hac had hbc hbd hcd) <;>
    first
    | exact Or.inl ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    | exact Or.inr (Or.inl ⟨‹_›, ‹_›, ‹_›, ‹_›⟩)
    | exact Or.inr (Or.inr ⟨‹_›, ‹_›, ‹_›, ‹_›⟩)



/-- the segment `L[a..b]` -/
def seg (L : List W) (a b : ℕ) : List W := (L.take (b + 1)).drop a

theorem seg_length {L : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (seg L a b).length = b - a + 1 := by
  simp [seg]; omega

theorem seg_getElem {L : List W} {a b m : ℕ} (h : m < (seg L a b).length) :
    (seg L a b)[m] = L[a + m]'(by simp [seg] at h; omega) := by
  simp [seg]

theorem seg_head {L : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (seg L a b).head? = some L[a] := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [seg_length hab hb]; omega),
    seg_getElem]; simp

theorem seg_last {L : List W} {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (seg L a b).getLast? = some L[b] := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [seg_length hab hb]; omega),
    seg_getElem]
  congr 2; rw [seg_length hab hb]; omega

theorem seg_mem {L : List W} {a b : ℕ} {z : W} (hz : z ∈ seg L a b) :
    ∃ k, ∃ hk : k < L.length, L[k] = z ∧ a ≤ k ∧ k ≤ b := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
  have hm' := hm
  simp [seg] at hm'
  exact ⟨a + m, by omega, (seg_getElem hm).symm, by omega, by omega⟩

theorem seg_interior {L : List W} {a b : ℕ} {z : W} (hz : z ∈ (seg L a b).tail.dropLast) :
    ∃ k, ∃ hk : k < L.length, L[k] = z ∧ a < k ∧ k < b := by
  obtain ⟨m, hm, hm0, rfl⟩ := mem_interior_iff.mp hz
  have hm' := hm
  simp [seg] at hm'
  exact ⟨a + m, by omega, (seg_getElem _).symm, by omega, by omega⟩

theorem seg_nodup {L : List W} (h : L.Nodup) (a b : ℕ) : (seg L a b).Nodup :=
  (h.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)

theorem seg_chain {L : List W} {R : W → W → Prop} (h : L.IsChain R) (a b : ℕ) :
    (seg L a b).IsChain R := (h.take _).drop _



theorem tl_cons2 (ℓ : W → W → ℕ) (a b : W) (l : List W) :
    trackLen ℓ (a :: b :: l) = ℓ a b + trackLen ℓ (b :: l) := by
  simp [trackLen]

theorem tl_pair (ℓ : W → W → ℕ) (a b : W) : trackLen ℓ [a, b] = ℓ a b := by
  simp [trackLen]

theorem tl_triple (ℓ : W → W → ℕ) (a b c : W) : trackLen ℓ [a, b, c] = ℓ a b + ℓ b c := by
  simp [trackLen]

theorem tl_ge {J : SimpleGraph W} (ℓ : W → W → ℕ) (hℓ : ∀ u v, J.Adj u v → 1 ≤ ℓ u v) :
    ∀ L : List W, L.IsChain J.Adj → L.length ≤ trackLen ℓ L + 1 := by
  intro L
  induction L with
  | nil => intro; simp
  | cons a l ih =>
    intro hc
    cases l with
    | nil => simp [trackLen]
    | cons b l =>
      have hab := (List.isChain_cons_cons.mp hc).1
      have h1 := ih (List.isChain_cons_cons.mp hc).2
      rw [tl_cons2]
      have h2 := hℓ a b hab
      simp only [List.length_cons] at h1 ⊢
      omega

theorem zipWith_reverse' {β : Type*} (f : W → W → β) (L : List W) :
    List.zipWith f L.reverse L.reverse.tail =
      (List.zipWith (fun x y => f y x) L L.tail).reverse := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_zipWith, List.getElem_reverse, List.getElem_tail, List.length_reverse,
      List.length_zipWith, List.length_tail] at h1 h2 ⊢
    congr 1 <;> congr 1 <;> omega

theorem tl_reverse {J : SimpleGraph W} (ℓ : W → W → ℕ) (hs : ∀ u v, J.Adj u v → ℓ v u = ℓ u v) :
    ∀ L : List W, L.IsChain J.Adj → trackLen ℓ L.reverse = trackLen ℓ L := by
  intro L hc
  simp only [trackLen]
  rw [zipWith_reverse', List.sum_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_zipWith, List.getElem_tail]
  simp at h1
  exact hs _ _ (List.isChain_iff_getElem.mp hc n (by omega))

theorem tl_parity {J : SimpleGraph W} (ℓ : W → W → ℕ) (col : W → ZMod 2)
    (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2)) :
    ∀ (L : List W) (x y : W), L.IsChain J.Adj → L.head? = some x → L.getLast? = some y →
      ((trackLen ℓ L : ℕ) : ZMod 2) = col x + col y := by
  intro L
  induction L with
  | nil => intro x y _ h; simp at h
  | cons a l ih =>
    intro x y hc hx hy
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases l with
    | nil =>
      simp at hy; subst hy
      simp only [trackLen, List.tail_cons, List.zipWith_nil_right, List.sum_nil, Nat.cast_zero]
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    | cons b l =>
      have hab := (List.isChain_cons_cons.mp hc).1
      have := ih b y (List.isChain_cons_cons.mp hc).2 rfl (by
        rw [List.getLast?_cons_cons] at hy; exact hy)
      rw [tl_cons2, Nat.cast_add, this, ← hcol a b hab]
      have h2 : col b + col b = 0 := by
        rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      linear_combination h2


theorem seg_pair {L : List W} {k : ℕ} (hk : k + 1 < L.length) :
    seg L k (k + 1) = [L[k], L[k+1]] := by
  apply List.ext_getElem
  · rw [seg_length (by omega) hk]; simp
  · intro n h1 h2
    rw [seg_getElem]
    simp at h2
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp

theorem interior_of_ne {L : List W} {z : W} (hz : z ∈ L) (h1 : L.head? ≠ some z)
    (h2 : L.getLast? ≠ some z) : z ∈ L.tail.dropLast := by
  rcases mem_trichotomy hz with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

theorem ne_of_interior {L : List W} (hn : L.Nodup) {z : W} (hz : z ∈ L.tail.dropLast) :
    L.head? ≠ some z ∧ L.getLast? ≠ some z := by
  obtain ⟨t, ht, h0, rfl⟩ := mem_interior_iff.mp hz
  constructor
  · intro h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at h
    have := hn.getElem_inj_iff.mp h; omega
  · intro h
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj] at h
    have := hn.getElem_inj_iff.mp h; omega

theorem join {J : SimpleGraph W} (S2 S3 : List W) (p q : W) (k : ℕ) (hk : k + 1 < S2.length)
    (hS2l : S2.getLast? = some p) (hS3h : S3.head? = some S2[k]) (hS3l : S3.getLast? = some q)
    (hn2 : S2.Nodup) (hn3 : S3.Nodup) (hc2 : S2.IsChain J.Adj) (hc3 : S3.IsChain J.Adj)
    (hdisj : ∀ z ∈ S3.tail, z ∉ S2) (hq : q ∉ S2) :
    ∃ L : List W, L.head? = some p ∧ L.getLast? = some q ∧ L.Nodup ∧ L.IsChain J.Adj ∧
      3 ≤ L.length ∧ (∀ z ∈ L, z ∈ S2 ∨ z ∈ S3) ∧
      ∀ z ∈ L.tail.dropLast, (z ∈ S2 ∧ z ≠ p) ∨ z ∈ S3.tail.dropLast := by
  obtain ⟨a, s3t, rfl⟩ : ∃ a s3t, S3 = a :: s3t := by
    cases S3 with
    | nil => simp at hS3h
    | cons a s => exact ⟨a, s, rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at hS3h
  subst hS3h
  have hne : s3t ≠ [] := by
    intro h; subst h; simp at hS3l; exact hq (hS3l ▸ List.getElem_mem _)
  have hdl : (S2.drop k).getLast? = some p := by
    rw [List.getLast?_drop, if_neg (by omega), hS2l]
  have hdh : (S2.drop k).head? = some S2[k] := by
    rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have hdne : S2.drop k ≠ [] := by simp; omega
  set L := (S2.drop k).reverse ++ s3t with hL
  have hLn : L.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (hn2.sublist (List.drop_sublist _ _)),
      (List.nodup_cons.mp hn3).2, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact hdisj x (by simpa using hy) (List.mem_of_mem_drop (List.mem_reverse.mp hx))
  have hLh : L.head? = some p := by
    rw [hL, List.head?_append, List.head?_reverse, hdl]; rfl
  have hLl : L.getLast? = some q := by
    rw [hL, List.getLast?_append_of_ne_nil _ hne]
    obtain ⟨b, s', hbs⟩ := List.exists_cons_of_ne_nil hne
    have h := hS3l
    rw [hbs, List.getLast?_cons_cons] at h
    rw [hbs]; exact h
  refine ⟨L, hLh, hLl, hLn, ?_, ?_, ?_, ?_⟩
  · rw [hL, List.isChain_append]
    refine ⟨?_, (List.isChain_cons.mp hc3).2, ?_⟩
    · rw [List.isChain_reverse]; exact (hc2.drop k).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [List.getLast?_reverse, hdh] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact (List.isChain_cons.mp hc3).1 y hy
  · have h1 : 2 ≤ (S2.drop k).length := by simp; omega
    have h2 : 1 ≤ s3t.length := List.length_pos_iff.mpr hne
    simp only [hL, List.length_append, List.length_reverse]; omega
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact Or.inl (List.mem_of_mem_drop (List.mem_reverse.mp h))
    · exact Or.inr (List.mem_cons_of_mem _ h)
  · intro z hz
    obtain ⟨n1, n2⟩ := ne_of_interior hLn hz
    have hzL : z ∈ L := List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)
    rcases List.mem_append.mp hzL with h | h
    · exact Or.inl ⟨List.mem_of_mem_drop (List.mem_reverse.mp h),
        fun e => n1 (by rw [hLh, e])⟩
    · right
      refine interior_of_ne (List.mem_cons_of_mem _ h) ?_ ?_
      · intro e; simp at e; subst e
        exact hdisj _ (by simpa using h) (List.getElem_mem _)
      · intro e; rw [hS3l] at e; exact n2 (by rw [hLl, e])

theorem degen_t {J : SimpleGraph W} (ℓ : W → W → ℕ) (hs : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (t : Fin 4 → Fin 4 → List W) (hc : ∀ i j : Fin 4, i < j → (t i j).IsChain J.Adj)
    (h : IsDegenK4Sub ℓ (fun i j => if i < j then t i j else (t j i).reverse)) :
    (trackLen ℓ (t 0 1) = 1 ∧ trackLen ℓ (t 1 2) = 1 ∧ trackLen ℓ (t 2 3) = 1 ∧
        trackLen ℓ (t 0 3) = 1) ∨
      (trackLen ℓ (t 0 1) = 1 ∧ trackLen ℓ (t 1 3) = 1 ∧ trackLen ℓ (t 2 3) = 1 ∧
        trackLen ℓ (t 0 2) = 1) ∨
      (trackLen ℓ (t 0 2) = 1 ∧ trackLen ℓ (t 1 2) = 1 ∧ trackLen ℓ (t 1 3) = 1 ∧
        trackLen ℓ (t 0 3) = 1) := by
  set T : Fin 4 → Fin 4 → List W := fun i j => if i < j then t i j else (t j i).reverse
  have hsym : ∀ i j, trackLen ℓ (T i j) = 1 → trackLen ℓ (T j i) = 1 := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [T, if_pos h, if_neg (not_lt.mpr h.le)] at hij ⊢
      rw [tl_reverse ℓ hs _ (hc i j h)]; exact hij
    · exact hij
    · simp only [T, if_pos h, if_neg (not_lt.mpr h.le)] at hij ⊢
      rw [tl_reverse ℓ hs _ (hc j i h)] at hij; exact hij
  have := degen_cases (fun i j => trackLen ℓ (T i j) = 1) hsym h
  simpa [T] using this

end S58aLib


open SPGT StrongPerfectGraph.Main SPGT.S58a S58aLib

namespace S58aCA
variable {W : Type*}

def caLo (i j m n : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, m + n, i + 1, 0], ![0, 0, m, m + j + 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

def caHi (i j m n : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, m + n + 2, m, i + 1], ![0, 0, m + j + 1, m + n], ![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem ca_arith (i j m n : ℕ) (h1 : i + 2 ≤ m) (h2 : j + 2 ≤ n) :
    (∀ p q k : Fin 4, p < q → ¬ (caLo i j m n p q < ![i + 1, m + j + 1, m, m + n] k ∧
      ![i + 1, m + j + 1, m, m + n] k < caHi i j m n p q)) ∧
    (∀ p q r u : Fin 4, p < q → r < u → (p ≠ r ∨ q ≠ u) → ∀ x : ℕ,
      ¬ (caLo i j m n p q < x ∧ x < caHi i j m n p q ∧ caLo i j m n r u < x ∧
        x < caHi i j m n r u)) := by
  constructor
  · intro p q k hpq
    fin_cases p <;> fin_cases q <;> fin_cases k <;> simp [caLo, caHi] at hpq ⊢ <;> omega
  · intro p q r u hpq hru hne x
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases u <;>
      simp [caLo, caHi] at hpq hru hne ⊢ <;> omega

theorem seg_dropLast_mem {L : List W} {a b : ℕ} {z : W} (hz : z ∈ (seg L a b).dropLast) :
    ∃ k, ∃ hk : k < L.length, L[k] = z ∧ a ≤ k ∧ k < b := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
  have hm' := hm
  simp only [List.length_dropLast] at hm'
  have hm'' := hm'
  simp [seg] at hm''
  refine ⟨a + m, by omega, ?_, by omega, by omega⟩
  rw [List.getElem_dropLast, seg_getElem]

theorem interior_snoc {A : List W} (hA : A ≠ []) (b : W) : (A ++ [b]).tail.dropLast = A.tail := by
  obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  simp

theorem pair_of_len {L : List W} {a b : W} (hl : L.length = 2) (hh : L.head? = some a)
    (hg : L.getLast? = some b) : L = [a, b] := by
  match L, hl with
  | [x, y], _ => simp at hh hg; rw [hh, hg]

theorem seg_pair' {L : List W} {k l : ℕ} (hkl : l = k + 1) (hl : l < L.length) :
    seg L k l = [L[k]'(by omega), L[l]] := by
  subst hkl; exact seg_pair hl

theorem getElem_idx {L : List W} {a b : ℕ} (h : a = b) (ha : a < L.length) :
    L[a] = L[b]'(h ▸ ha) := by subst h; rfl

theorem seg_last2 {L : List W} {j : ℕ} (h : j + 2 = L.length) :
    seg L j (L.length - 1) = [L[L.length - 2]'(by omega), L[L.length - 1]'(by omega)] := by
  obtain rfl : j = L.length - 2 := by omega
  exact seg_pair' (by omega) (by omega)

theorem zmod2_contra (a b c : ZMod 2) (h1 : (1 : ZMod 2) = a + b) (h2 : (1 : ZMod 2) = a + c)
    (h3 : b + c = 1) : False := by
  revert a b c; decide

/-- Claim A of the proof of CRST 5.3 (normalized orientation). -/
theorem claimA [DecidableEq W] {J : SimpleGraph W} (ℓ : W → W → ℕ)
    (hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v) (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (col : W → ZMod 2) (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2))
    (P Q R : List W) (hP : IsTrackIn J P) (hQ : IsTrackIn J Q) (hPQ : ∀ z ∈ P, z ∉ Q)
    (hm : 2 ≤ P.length) (hn : 2 ≤ Q.length)
    (c11 : J.Adj P[0] Q[0]) (c1n : J.Adj P[0] Q[Q.length - 1])
    (cm1 : J.Adj P[P.length - 1] Q[0]) (cmn : J.Adj P[P.length - 1] Q[Q.length - 1])
    (lmn : ℓ P[P.length - 1] Q[Q.length - 1] = 1)
    (i j : ℕ) (hi : i + 2 ≤ P.length) (hj : j + 2 ≤ Q.length)
    (hR : IsTrackIn J R) (hRh : R.head? = some P[i]) (hRl : R.getLast? = some Q[j])
    (hRi : ∀ z ∈ R.tail.dropLast, z ∉ P ∧ z ∉ Q) (hRc : ¬ (i = 0 ∧ j = 0 ∧ R.length = 2)) :
    (∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T) ∨
      (R.length = 2 ∧ i + 2 = P.length ∧ j + 2 = Q.length ∧ ℓ P[i] Q[j] = 1 ∧
        ℓ P[P.length - 2] P[P.length - 1] = 1 ∧ ℓ Q[Q.length - 2] Q[Q.length - 1] = 1) := by
  set m := P.length with hmdef
  set n := Q.length with hndef
  obtain ⟨hPne, hPn, hPc⟩ := hP
  obtain ⟨hQne, hQn, hQc⟩ := hQ
  have hPQn : (P ++ Q).Nodup :=
    List.nodup_append.mpr ⟨hPn, hQn, fun x hx y hy hxy => hPQ x hx (hxy ▸ hy)⟩
  let pos : W → ℕ := fun z => (P ++ Q).idxOf z + 1
  have posP : ∀ k (hk : k < m), pos P[k] = k + 1 := by
    intro k hk
    have h1 : (P ++ Q)[k]'(by simp; omega) = P[k] := List.getElem_append_left hk
    simp only [pos]; rw [← h1, hPQn.idxOf_getElem]
  have posQ : ∀ k (hk : k < n), pos Q[k] = m + k + 1 := by
    intro k hk
    have h1 : (P ++ Q)[m + k]'(by simp; omega) = Q[k] := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    simp only [pos]; rw [← h1, hPQn.idxOf_getElem]
  have posOut : ∀ z, z ∉ P → z ∉ Q → pos z = m + n + 1 := by
    intro z h1 h2
    simp only [pos]; rw [List.idxOf_eq_length (by simp [h1, h2])]; simp [m, n]
  -- tracks
  let x : Fin 4 → W := ![P[i], Q[j], P[m - 1], Q[n - 1]]
  let t02 := seg P i (m - 1)
  let t03 := (seg P 0 i).reverse ++ [Q[n - 1]]
  let t12 := (seg Q 0 j).reverse ++ [P[m - 1]]
  let t13 := seg Q j (n - 1)
  let t23 := [P[m - 1], Q[n - 1]]
  let t : Fin 4 → Fin 4 → List W :=
    ![![[], R, t02, t03], ![[], [], t12, t13], ![[], [], [], t23], ![[], [], [], []]]
  have segne : ∀ (L : List W) a b, a ≤ b → b < L.length → seg L a b ≠ [] := by
    intro L a b hab hb h
    have := seg_length hab hb; rw [h] at this; simp at this
  have hxpos : ∀ k : Fin 4, pos (x k) = ![i + 1, m + j + 1, m, m + n] k := by
    intro k
    fin_cases k
    · exact posP i (by omega)
    · exact posQ j (by omega)
    · show pos P[m - 1] = m; rw [posP (m - 1) (by omega)]; omega
    · show pos Q[n - 1] = m + n; rw [posQ (n - 1) (by omega)]; omega
  obtain ⟨ar1, ar2⟩ := ca_arith i j m n hi hj
  have hx : Function.Injective x := by
    intro p q hpq
    have := congrArg pos hpq
    rw [hxpos, hxpos] at this
    fin_cases p <;> fin_cases q <;> simp at this ⊢ <;> omega
  -- interval facts
  have I01 : ∀ z ∈ R.tail.dropLast, m + n < pos z ∧ pos z < m + n + 2 := by
    intro z hz; obtain ⟨h1, h2⟩ := hRi z hz; rw [posOut z h1 h2]; omega
  have I02 : ∀ z ∈ t02.tail.dropLast, i + 1 < pos z ∧ pos z < m := by
    intro z hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_interior hz
    rw [posP k hk]; omega
  have I03 : ∀ z ∈ t03.tail.dropLast, 0 < pos z ∧ pos z < i + 1 := by
    intro z hz
    simp only [t03] at hz
    rw [interior_snoc (by simpa using segne P 0 i (by omega) (by omega)), List.tail_reverse,
      List.mem_reverse] at hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_dropLast_mem hz
    rw [posP k hk]; omega
  have I12 : ∀ z ∈ t12.tail.dropLast, m < pos z ∧ pos z < m + j + 1 := by
    intro z hz
    simp only [t12] at hz
    rw [interior_snoc (by simpa using segne Q 0 j (by omega) (by omega)), List.tail_reverse,
      List.mem_reverse] at hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_dropLast_mem hz
    rw [posQ k hk]; omega
  have I13 : ∀ z ∈ t13.tail.dropLast, m + j + 1 < pos z ∧ pos z < m + n := by
    intro z hz
    obtain ⟨k, hk, rfl, h1, h2⟩ := seg_interior hz
    rw [posQ k hk]; omega
  have hI : ∀ p q : Fin 4, p < q → ∀ z ∈ (t p q).tail.dropLast,
      caLo i j m n p q < pos z ∧ pos z < caHi i j m n p q := by
    intro p q hpq z hz
    fin_cases p <;> fin_cases q <;> simp at hpq
    · exact I01 z hz
    · exact I02 z hz
    · exact I03 z hz
    · exact I12 z hz
    · exact I13 z hz
    · simp [t, t23] at hz
  -- track facts
  have f01 : IsTrackIn J R ∧ R.head? = some (x 0) ∧ R.getLast? = some (x 1) := ⟨hR, hRh, hRl⟩
  have f02 : IsTrackIn J t02 ∧ t02.head? = some (x 0) ∧ t02.getLast? = some (x 2) :=
    ⟨⟨segne _ _ _ (by omega) (by omega), seg_nodup hPn _ _, seg_chain hPc _ _⟩,
      seg_head (by omega) (by omega), seg_last (by omega) (by omega)⟩
  have f13 : IsTrackIn J t13 ∧ t13.head? = some (x 1) ∧ t13.getLast? = some (x 3) :=
    ⟨⟨segne _ _ _ (by omega) (by omega), seg_nodup hQn _ _, seg_chain hQc _ _⟩,
      seg_head (by omega) (by omega), seg_last (by omega) (by omega)⟩
  have snocTrack : ∀ (L : List W) (a b : ℕ) (y : W) (hab : a ≤ b) (hb : b < L.length), L.Nodup →
      L.IsChain J.Adj → y ∉ L → J.Adj L[a] y →
      IsTrackIn J ((seg L a b).reverse ++ [y]) ∧ ((seg L a b).reverse ++ [y]).head? = some L[b] ∧
        ((seg L a b).reverse ++ [y]).getLast? = some y := by
    intro L a b y hab hb hLn hLc hy hadj
    have hne : (seg L a b).reverse ≠ [] := by simpa using segne L a b hab hb
    refine ⟨⟨by simp, ?_, ?_⟩, ?_, by simp⟩
    · refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (seg_nodup hLn _ _), by simp,
        fun u hu v hv huv => ?_⟩
      simp at hv; subst hv; subst huv
      obtain ⟨k, hk, hk', -, -⟩ := seg_mem (List.mem_reverse.mp hu)
      exact hy (hk' ▸ List.getElem_mem _)
    · rw [List.isChain_append]
      refine ⟨?_, List.isChain_singleton _, ?_⟩
      · rw [List.isChain_reverse]; exact (seg_chain hLc _ _).imp (fun a b h => h.symm)
      · intro u hu v hv
        rw [List.getLast?_reverse, seg_head hab hb] at hu
        simp at hu hv; subst hu; subst hv; exact hadj
    · rw [List.head?_append, List.head?_reverse, seg_last hab hb]; rfl
  have f03 : IsTrackIn J t03 ∧ t03.head? = some (x 0) ∧ t03.getLast? = some (x 3) :=
    snocTrack P 0 i Q[n - 1] (by omega) (by omega) hPn hPc
      (fun h => hPQ _ h (List.getElem_mem _)) c1n
  have f12 : IsTrackIn J t12 ∧ t12.head? = some (x 1) ∧ t12.getLast? = some (x 2) :=
    snocTrack Q 0 j P[m - 1] (by omega) (by omega) hQn hQc
      (fun h => hPQ _ (List.getElem_mem _) h) cm1.symm
  have f23 : IsTrackIn J t23 ∧ t23.head? = some (x 2) ∧ t23.getLast? = some (x 3) := by
    refine ⟨⟨by simp [t23], ?_, List.isChain_pair.mpr cmn⟩, rfl, rfl⟩
    simp only [t23, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact fun h => hPQ _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _)
  have hK := mkK4pos pos x t (caLo i j m n) (caHi i j m n) hx (by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp at hpq
      · exact f01
      · exact f02
      · exact f03
      · exact f12
      · exact f13
      · exact f23) hI (by intro p q k hpq; rw [hxpos]; exact ar1 p q k hpq) ar2
  by_cases hdeg : IsDegenK4Sub ℓ (fun p q => if p < q then t p q else (t q p).reverse)
  swap
  · exact Or.inl ⟨x, _, hK, hdeg⟩
  right
  have hct : ∀ p q : Fin 4, p < q → (t p q).IsChain J.Adj := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq
    · exact f01.1.2.2
    · exact f02.1.2.2
    · exact f03.1.2.2
    · exact f12.1.2.2
    · exact f13.1.2.2
    · exact f23.1.2.2
  have lR : 2 ≤ R.length := by
    have hRne := hR.1
    rcases R with _ | ⟨a, _ | ⟨b, R'⟩⟩
    · exact absurd rfl hRne
    · simp at hRh hRl
      exact absurd (hRh.symm.trans hRl ▸ List.getElem_mem (show i < P.length by omega))
        (hPQ _ (List.getElem_mem (show i < P.length by omega)) |> fun h => by
          intro h'; exact h (by rw [hRh.symm.trans hRl]; exact List.getElem_mem _))
    · simp
  have l02 : t02.length = m - i := by simp only [t02]; rw [seg_length (by omega) (by omega)]; omega
  have l03 : t03.length = i + 2 := by
    simp only [t03, List.length_append, List.length_reverse, List.length_singleton]
    rw [seg_length (by omega) (by omega)]; omega
  have l12 : t12.length = j + 2 := by
    simp only [t12, List.length_append, List.length_reverse, List.length_singleton]
    rw [seg_length (by omega) (by omega)]; omega
  have l13 : t13.length = n - j := by simp only [t13]; rw [seg_length (by omega) (by omega)]; omega
  rcases degen_t ℓ hsym t hct hdeg with ⟨e01, e12, e23, e03⟩ | ⟨e01, e13, e23, e02⟩ |
      ⟨e02, e12, e13, e03⟩
  · exfalso
    have e01' : trackLen ℓ R = 1 := e01
    have e12' : trackLen ℓ t12 = 1 := e12
    have e03' : trackLen ℓ t03 = 1 := e03
    have g01 := tl_ge ℓ hpos R hR.2.2
    have g12 := tl_ge ℓ hpos t12 f12.1.2.2
    have g03 := tl_ge ℓ hpos t03 f03.1.2.2
    exact hRc ⟨by omega, by omega, by omega⟩
  · have e01' : trackLen ℓ R = 1 := e01
    have e13' : trackLen ℓ t13 = 1 := e13
    have e02' : trackLen ℓ t02 = 1 := e02
    have g01 := tl_ge ℓ hpos R hR.2.2
    have g13 := tl_ge ℓ hpos t13 f13.1.2.2
    have g02 := tl_ge ℓ hpos t02 f02.1.2.2
    have hRl2 : R.length = 2 := by omega
    have hi2 : i + 2 = m := by omega
    have hj2 : j + 2 = n := by omega
    refine ⟨hRl2, hi2, hj2, ?_, ?_, ?_⟩
    · rw [pair_of_len hRl2 hRh hRl, tl_pair] at e01'; exact e01'
    · have h2 : t02 = [P[m - 2]'(by omega), P[m - 1]'(by omega)] := seg_last2 hi2
      rw [h2, tl_pair] at e02'; exact e02'
    · have h2 : t13 = [Q[n - 2]'(by omega), Q[n - 1]'(by omega)] := seg_last2 hj2
      rw [h2, tl_pair] at e13'; exact e13'
  · exfalso
    have e02' : trackLen ℓ t02 = 1 := e02
    have e03' : trackLen ℓ t03 = 1 := e03
    have q1 := tl_parity ℓ col hcol t02 _ _ f02.1.2.2 f02.2.1 f02.2.2
    have q2 := tl_parity ℓ col hcol t03 _ _ f03.1.2.2 f03.2.1 f03.2.2
    have q3 := hcol _ _ cmn
    rw [e02'] at q1; rw [e03'] at q2; rw [lmn] at q3
    exact zmod2_contra _ _ _ (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3)


/-- the configuration of the source's proof: disjoint tracks `P = p₁…p_m`, `Q = q₁…q_n` with the
four corner edges `p₁q₁, p₁q_n, p_mq₁, p_mq_n` of branch length one -/
def Cfg (J : SimpleGraph W) (ℓ : W → W → ℕ) (P Q : List W) : Prop :=
  IsTrackIn J P ∧ IsTrackIn J Q ∧ (∀ z ∈ P, z ∉ Q) ∧ ∃ (_ : 2 ≤ P.length) (_ : 2 ≤ Q.length),
    (J.Adj P[0] Q[0] ∧ ℓ P[0] Q[0] = 1) ∧ (J.Adj P[0] Q[Q.length - 1] ∧ ℓ P[0] Q[Q.length - 1] = 1) ∧
    (J.Adj P[P.length - 1] Q[0] ∧ ℓ P[P.length - 1] Q[0] = 1) ∧
    (J.Adj P[P.length - 1] Q[Q.length - 1] ∧ ℓ P[P.length - 1] Q[Q.length - 1] = 1)

theorem cfg_revP {J : SimpleGraph W} {ℓ : W → W → ℕ} {P Q : List W} (h : Cfg J ℓ P Q) :
    Cfg J ℓ P.reverse Q := by
  obtain ⟨hP, hQ, hPQ, hm, hn, c11, c1n, cm1, cmn⟩ := h
  refine ⟨isTrackIn_reverse hP, hQ, fun z hz => hPQ z (List.mem_reverse.mp hz), by simpa using hm,
    hn, ?_, ?_, ?_, ?_⟩
  · simpa [List.getElem_reverse] using cm1
  · simpa [List.getElem_reverse] using cmn
  · simpa [List.getElem_reverse] using c11
  · simpa [List.getElem_reverse] using c1n

theorem cfg_revQ {J : SimpleGraph W} {ℓ : W → W → ℕ} {P Q : List W} (h : Cfg J ℓ P Q) :
    Cfg J ℓ P Q.reverse := by
  obtain ⟨hP, hQ, hPQ, hm, hn, c11, c1n, cm1, cmn⟩ := h
  refine ⟨hP, isTrackIn_reverse hQ, fun z hz h' => hPQ z hz (List.mem_reverse.mp h'), hm,
    by simpa using hn, ?_, ?_, ?_, ?_⟩
  · simpa [List.getElem_reverse] using c1n
  · simpa [List.getElem_reverse] using c11
  · simpa [List.getElem_reverse] using cmn
  · simpa [List.getElem_reverse] using cm1

/-- six vertices spanning a `K_{3,3}` whose nine edges have branch length one -/
def K33In (J : SimpleGraph W) (ℓ : W → W → ℕ) : Prop :=
  ∃ a b : Fin 3 → W, Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
    ∀ i j, J.Adj (a i) (b j) ∧ ℓ (a i) (b j) = 1

theorem fin3_all2 (R : Fin 3 → Fin 3 → Prop) (h00 : R 0 0) (h01 : R 0 1) (h02 : R 0 2)
    (h10 : R 1 0) (h11 : R 1 1) (h12 : R 1 2) (h20 : R 2 0) (h21 : R 2 1) (h22 : R 2 2) :
    ∀ p q, R p q := by
  intro p q; fin_cases p <;> fin_cases q <;> assumption

theorem vinj_a : ∀ p q : Fin 3, (![0, 2, 4] : Fin 3 → ℕ) p = ![0, 2, 4] q → p = q := by decide
theorem vinj_b : ∀ p q : Fin 3, (![3, 5, 1] : Fin 3 → ℕ) p = ![3, 5, 1] q → p = q := by decide
theorem vne_ab : ∀ p q : Fin 3, (![0, 2, 4] : Fin 3 → ℕ) p ≠ ![3, 5, 1] q := by decide

theorem list3 (L : List W) (h : L.length = 3) :
    L = [L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)] := by
  match L, h with
  | [a, b, c], _ => rfl

theorem k33_of_six {J : SimpleGraph W} {ℓ : W → W → ℕ} (p0 p1 p2 q0 q1 q2 : W)
    (hsix : [p0, p1, p2, q0, q1, q2].Nodup)
    (h00 : J.Adj p0 q0 ∧ ℓ p0 q0 = 1) (h01 : J.Adj p0 q2 ∧ ℓ p0 q2 = 1)
    (h02 : J.Adj p0 p1 ∧ ℓ p0 p1 = 1) (h10 : J.Adj p2 q0 ∧ ℓ p2 q0 = 1)
    (h11 : J.Adj p2 q2 ∧ ℓ p2 q2 = 1) (h12 : J.Adj p2 p1 ∧ ℓ p2 p1 = 1)
    (h20 : J.Adj q1 q0 ∧ ℓ q1 q0 = 1) (h21 : J.Adj q1 q2 ∧ ℓ q1 q2 = 1)
    (h22 : J.Adj q1 p1 ∧ ℓ q1 p1 = 1) : K33In J ℓ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
    List.nodup_nil, and_true] at hsix
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨m1, m2, m3, m4⟩, ⟨k1, k2, k3⟩, ⟨j1, j2⟩, i1, -⟩ := hsix
  refine ⟨![p0, p2, q1], ![q0, q2, p1], ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> first | exact absurd hpq ‹_› |
      exact absurd hpq.symm ‹_›
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> first | exact absurd hpq ‹_› |
      exact absurd hpq.symm ‹_›
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq <;> first | exact absurd hpq ‹_› |
      exact absurd hpq.symm ‹_›
  · intro p q
    fin_cases p <;> fin_cases q
    exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22]

theorem claimB_final {J : SimpleGraph W} {ℓ : W → W → ℕ}
    (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v) (P Q R : List W)
    (hP : IsTrackIn J P) (hQ : IsTrackIn J Q) (hPQ : ∀ z ∈ P, z ∉ Q)
    (hm : P.length = 3) (hn : Q.length = 3)
    (c11 : J.Adj P[0] Q[0] ∧ ℓ P[0] Q[0] = 1) (c13 : J.Adj P[0] Q[2] ∧ ℓ P[0] Q[2] = 1)
    (c31 : J.Adj P[2] Q[0] ∧ ℓ P[2] Q[0] = 1) (c33 : J.Adj P[2] Q[2] ∧ ℓ P[2] Q[2] = 1)
    (lP10 : ℓ P[1] P[0] = 1) (lP12 : ℓ P[1] P[2] = 1) (lQ10 : ℓ Q[1] Q[0] = 1)
    (lQ12 : ℓ Q[1] Q[2] = 1) (hR : IsTrackIn J R) (hRe : R = [P[1], Q[1]])
    (lR : ℓ P[1] Q[1] = 1) : K33In J ℓ := by
  match P, Q, hm, hn with
  | [p0, p1, p2], [q0, q1, q2], _, _ =>
    subst hRe
    obtain ⟨-, hPn, hPc⟩ := hP
    obtain ⟨-, hQn, hQc⟩ := hQ
    obtain ⟨-, -, hRc⟩ := hR
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hPc hQc hRc
    have hsix : [p0, p1, p2, q0, q1, q2].Nodup := by
      have : ([p0, p1, p2] ++ [q0, q1, q2]).Nodup :=
        List.nodup_append.mpr ⟨hPn, hQn, fun x hx y hy hxy => hPQ x hx (hxy ▸ hy)⟩
      simpa using this
    exact k33_of_six p0 p1 p2 q0 q1 q2 hsix c11 c13
      ⟨hPc.1, by rw [hsym _ _ hPc.1] at lP10; exact lP10⟩ c31 c33
      ⟨hPc.2.symm, by rw [hsym _ _ hPc.2]; exact lP12⟩
      ⟨hQc.1.symm, lQ10⟩ ⟨hQc.2, lQ12⟩ ⟨hRc.symm, by rw [hsym _ _ hRc]; exact lR⟩

theorem claimB_norm [DecidableEq W] {J : SimpleGraph W} (ℓ : W → W → ℕ)
    (hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v) (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (col : W → ZMod 2) (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2))
    (P Q R : List W) (hC : Cfg J ℓ P Q)
    (i j : ℕ) (hi : i + 2 ≤ P.length) (hj : j + 2 ≤ Q.length)
    (hR : IsTrackIn J R) (hRh : R.head? = some P[i]) (hRl : R.getLast? = some Q[j])
    (hRi : ∀ z ∈ R.tail.dropLast, z ∉ P ∧ z ∉ Q) (hRc : ¬ (i = 0 ∧ j = 0 ∧ R.length = 2)) :
    (∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T) ∨
      K33In J ℓ := by
  have hC' := hC
  obtain ⟨hP, hQ, hPQ, hm, hn, ⟨c11, l11⟩, ⟨c1n, l1n⟩, ⟨cm1, lm1⟩, ⟨cmn, lmn⟩⟩ := hC'
  rcases claimA ℓ hpos hsym col hcol P Q R hP hQ hPQ hm hn c11 c1n cm1 cmn lmn i j hi hj hR hRh hRl
    hRi hRc with h | ⟨hRl2, hi2, hj2, lR, lP, lQ⟩
  · exact Or.inl h
  -- m ≥ 3 and n ≥ 3 by parity
  have hm3 : 3 ≤ P.length := by
    by_contra hc
    have e : P.length = 2 := by omega
    have a01 : J.Adj P[0] P[1] := List.isChain_iff_getElem.mp hP.2.2 0 (by omega)
    have q1 := hcol _ _ a01
    have q2 := hcol _ _ c11
    have q3 := hcol _ _ cm1
    have lP' : ℓ P[0] P[1] = 1 := by
      have : P.length - 2 = 0 := by omega
      have h2 : P.length - 1 = 1 := by omega
      simp only [this, h2] at lP; exact lP
    have lm1' : ℓ P[1] Q[0] = 1 := by
      have h2 : P.length - 1 = 1 := by omega
      simp only [h2] at lm1; exact lm1
    have q3' : col P[1] + col Q[0] = ((ℓ P[1] Q[0] : ℕ) : ZMod 2) := by
      have h2 : P.length - 1 = 1 := by omega
      simp only [h2] at q3; exact q3
    rw [lP'] at q1; rw [l11] at q2; rw [lm1'] at q3'
    simp only [Nat.cast_one] at q1 q2 q3'
    exact zmod2_contra (col Q[0]) (col P[0]) (col P[1]) (by rw [add_comm]; exact q2.symm)
      (by rw [add_comm]; exact q3'.symm) q1
  have hn3 : 3 ≤ Q.length := by
    by_contra hc
    have e : Q.length = 2 := by omega
    have a01 : J.Adj Q[0] Q[1] := List.isChain_iff_getElem.mp hQ.2.2 0 (by omega)
    have q1 := hcol _ _ a01
    have q2 := hcol _ _ c11
    have q3 := hcol _ _ c1n
    have lQ' : ℓ Q[0] Q[1] = 1 := by
      have : Q.length - 2 = 0 := by omega
      have h2 : Q.length - 1 = 1 := by omega
      simp only [this, h2] at lQ; exact lQ
    have l1n' : ℓ P[0] Q[1] = 1 := by
      have h2 : Q.length - 1 = 1 := by omega
      simp only [h2] at l1n; exact l1n
    have q3' : col P[0] + col Q[1] = ((ℓ P[0] Q[1] : ℕ) : ZMod 2) := by
      have h2 : Q.length - 1 = 1 := by omega
      simp only [h2] at q3; exact q3
    rw [lQ'] at q1; rw [l11] at q2; rw [l1n'] at q3'
    simp only [Nat.cast_one] at q1 q2 q3'
    exact zmod2_contra (col P[0]) (col Q[0]) (col Q[1]) q2.symm q3'.symm q1
  -- reflect P
  have hCP := cfg_revP hC
  obtain ⟨hP', hQ', hPQ', hm', hn', ⟨c11', -⟩, ⟨c1n', -⟩, ⟨cm1', -⟩, ⟨cmn', lmn'⟩⟩ := hCP
  have eP : P.reverse[1]'(by simp; omega) = P[i] := by
    rw [List.getElem_reverse]; congr 1; omega
  rcases claimA ℓ hpos hsym col hcol P.reverse Q R hP' hQ' hPQ' hm' hn' c11' c1n' cm1' cmn' lmn'
    1 j (by simp; omega) hj hR (by rw [eP]; exact hRh) hRl
    (fun z hz => ⟨fun h => (hRi z hz).1 (List.mem_reverse.mp h), (hRi z hz).2⟩)
    (fun h => absurd h.1 one_ne_zero) with h | ⟨-, hi3, -, -, lP2, -⟩
  · exact Or.inl h
  -- reflect Q
  have hCQ := cfg_revQ hC
  obtain ⟨hP'', hQ'', hPQ'', hm'', hn'', ⟨c11'', -⟩, ⟨c1n'', -⟩, ⟨cm1'', -⟩, ⟨cmn'', lmn''⟩⟩ := hCQ
  have eQ : Q.reverse[1]'(by simp; omega) = Q[j] := by
    rw [List.getElem_reverse]; congr 1; omega
  rcases claimA ℓ hpos hsym col hcol P Q.reverse R hP'' hQ'' hPQ'' hm'' hn'' c11'' c1n'' cm1''
    cmn'' lmn'' i 1 hi (by simp; omega) hR hRh (by rw [eQ]; exact hRl) (fun z hz => ⟨(hRi z hz).1,
      fun h => (hRi z hz).2 (List.mem_reverse.mp h)⟩)
    (fun h => absurd h.2.1 one_ne_zero) with h | ⟨-, -, hj3, -, -, lQ2⟩
  · exact Or.inl h
  right
  simp only [List.length_reverse] at hi3 hj3 lP2 lQ2
  have hm3' : P.length = 3 := by omega
  have hn3' : Q.length = 3 := by omega
  have hi1 : i = 1 := by omega
  have hj1 : j = 1 := by omega
  subst hi1; subst hj1
  -- the nine edges
  have lP' : ℓ P[1] P[2] = 1 := by simpa [hm3'] using lP
  have lQ' : ℓ Q[1] Q[2] = 1 := by simpa [hn3'] using lQ
  have lP2' : ℓ P[1] P[0] = 1 := by simpa [List.getElem_reverse, hm3'] using lP2
  have lQ2' : ℓ Q[1] Q[0] = 1 := by simpa [List.getElem_reverse, hn3'] using lQ2
  have c1nx : J.Adj P[0] Q[2] ∧ ℓ P[0] Q[2] = 1 := by simpa [hn3'] using And.intro c1n l1n
  have cm1x : J.Adj P[2] Q[0] ∧ ℓ P[2] Q[0] = 1 := by simpa [hm3'] using And.intro cm1 lm1
  have cmnx : J.Adj P[2] Q[2] ∧ ℓ P[2] Q[2] = 1 := by simpa [hm3', hn3'] using And.intro cmn lmn
  exact claimB_final hsym P Q R hP hQ hPQ hm3' hn3' ⟨c11, l11⟩ c1nx cm1x cmnx lP2' lP' lQ2' lQ'
    hR (pair_of_len hRl2 hRh hRl) lR


theorem rev_get0 {L : List W} (h : 0 < L.length) :
    L.reverse[0]'(by simpa using h) = L[L.length - 1] := by
  rw [List.getElem_reverse]; simp

theorem claimB [DecidableEq W] {J : SimpleGraph W} (ℓ : W → W → ℕ)
    (hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v) (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (col : W → ZMod 2) (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2))
    (P Q R : List W) (hC : Cfg J ℓ P Q) (r1 rt : W) (hr1 : r1 ∈ P) (hrt : rt ∈ Q)
    (hR : IsTrackIn J R) (hRh : R.head? = some r1) (hRl : R.getLast? = some rt)
    (hRi : ∀ z ∈ R.tail.dropLast, z ∉ P ∧ z ∉ Q)
    (hRc : ¬ (R.length = 2 ∧ (P.head? = some r1 ∨ P.getLast? = some r1) ∧
      (Q.head? = some rt ∨ Q.getLast? = some rt))) :
    (∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T) ∨
      K33In J ℓ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr1
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrt
  have hm := hC.2.2.2.1
  have hn := hC.2.2.2.2.1
  have hPh : P.head? = some P[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hPl : P.getLast? = some P[P.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have hQh : Q.head? = some Q[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hQl : Q.getLast? = some Q[Q.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  by_cases hi' : i + 2 ≤ P.length <;> by_cases hj' : j + 2 ≤ Q.length
  · refine claimB_norm ℓ hpos hsym col hcol P Q R hC i j hi' hj' hR hRh hRl hRi ?_
    rintro ⟨rfl, rfl, h2⟩
    exact hRc ⟨h2, Or.inl hPh, Or.inl hQh⟩
  · have ej : j = Q.length - 1 := by omega
    have hC' := cfg_revQ hC
    have e : Q.reverse[0]'(by simp; omega) = Q[j] := by
      rw [rev_get0 (by omega)]; congr 1; omega
    refine claimB_norm ℓ hpos hsym col hcol P Q.reverse R hC' i 0 hi' (by simp; omega) hR hRh
      (by rw [e]; exact hRl) (fun z hz => ⟨(hRi z hz).1, fun h => (hRi z hz).2
        (List.mem_reverse.mp h)⟩) ?_
    rintro ⟨rfl, -, h2⟩
    refine hRc ⟨h2, Or.inl hPh, Or.inr ?_⟩
    rw [hQl]; congr 2; omega
  · have ei : i = P.length - 1 := by omega
    have hC' := cfg_revP hC
    have e : P.reverse[0]'(by simp; omega) = P[i] := by
      rw [rev_get0 (by omega)]; congr 1; omega
    refine claimB_norm ℓ hpos hsym col hcol P.reverse Q R hC' 0 j (by simp; omega) hj' hR
      (by rw [e]; exact hRh) hRl (fun z hz => ⟨fun h => (hRi z hz).1 (List.mem_reverse.mp h),
        (hRi z hz).2⟩) ?_
    rintro ⟨-, rfl, h2⟩
    refine hRc ⟨h2, Or.inr ?_, Or.inl hQh⟩
    rw [hPl]; congr 2; omega
  · have ei : i = P.length - 1 := by omega
    have ej : j = Q.length - 1 := by omega
    have hC' := cfg_revQ (cfg_revP hC)
    have e1 : P.reverse[0]'(by simp; omega) = P[i] := by
      rw [rev_get0 (by omega)]; congr 1; omega
    have e2 : Q.reverse[0]'(by simp; omega) = Q[j] := by
      rw [rev_get0 (by omega)]; congr 1; omega
    refine claimB_norm ℓ hpos hsym col hcol P.reverse Q.reverse R hC' 0 0 (by simp; omega)
      (by simp; omega) hR (by rw [e1]; exact hRh) (by rw [e2]; exact hRl)
      (fun z hz => ⟨fun h => (hRi z hz).1 (List.mem_reverse.mp h),
        fun h => (hRi z hz).2 (List.mem_reverse.mp h)⟩) ?_
    rintro ⟨-, -, h2⟩
    refine hRc ⟨h2, Or.inr ?_, Or.inr ?_⟩
    · rw [hPl]; congr 2; omega
    · rw [hQl]; congr 2; omega

end S58aCA


open SPGT StrongPerfectGraph.Main SPGT.S58a S58aLib

namespace S58aKX
variable {W : Type*}

def kxLo : Fin 4 → Fin 4 → ℕ := ![![0, 2, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
def kxHi (s : Bool) : Fin 4 → Fin 4 → ℕ :=
  ![![0, 4, 2, 1], ![0, 0, if s then 3 else 1, if s then 1 else 3], ![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem kx_arith (s : Bool) :
    (∀ p q k : Fin 4, p < q → ¬ (kxLo p q < (0 : ℕ) ∧ (0 : ℕ) < kxHi s p q)) ∧
    (∀ p q r u : Fin 4, p < q → r < u → (p ≠ r ∨ q ≠ u) → ∀ n : ℕ,
      ¬ (kxLo p q < n ∧ n < kxHi s p q ∧ kxLo r u < n ∧ n < kxHi s r u)) := by
  constructor
  · intro p q k hpq
    fin_cases p <;> fin_cases q <;> simp [kxLo, kxHi] at hpq ⊢
  · intro p q r u hpq hru hne n
    cases s <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases u <;>
      simp [kxLo, kxHi] at hpq hru hne ⊢ <;> omega

/-- A `K₄`-subdivision built from a path `P'` from `x0` to `x1` and five short tracks; it is
nondegenerate when `P'` and `t02` both have weighted length `≠ 1`. The flag `s` says whether the
second three-vertex track is `t12` (`s = true`) or `t13` (`s = false`). -/
theorem small_k4 [DecidableEq W] {J : SimpleGraph W} (ℓ : W → W → ℕ)
    (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (x0 x1 x2 x3 c d : W) (hsix : [x0, x1, x2, x3, c, d].Nodup) (P' : List W)
    (hP' : IsTrackIn J P') (hh : P'.head? = some x0) (hl : P'.getLast? = some x1)
    (hint : ∀ z ∈ P'.tail.dropLast, z ∉ [x0, x1, x2, x3, c, d]) (s : Bool)
    (a0c : J.Adj x0 c) (ac2 : J.Adj c x2) (a03 : J.Adj x0 x3) (a23 : J.Adj x2 x3)
    (a12 : if s then J.Adj x1 d ∧ J.Adj d x2 ∧ J.Adj x1 x3 else J.Adj x1 x2 ∧ J.Adj x1 d ∧ J.Adj d x3)
    (hl1 : trackLen ℓ P' ≠ 1) (hl2 : ℓ x0 c + ℓ c x2 ≠ 1) :
    ∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
    List.nodup_nil, and_true] at hsix
  obtain ⟨⟨n01, n02, n03, n0c, n0d⟩, ⟨n12, n13, n1c, n1d⟩, ⟨n23, n2c, n2d⟩, ⟨n3c, n3d⟩, ncd, -⟩ :=
    hsix
  let pos : W → ℕ := fun z => if z = c then 1 else if z = d then 2 else
    if z = x0 ∨ z = x1 ∨ z = x2 ∨ z = x3 then 0 else 3
  let x : Fin 4 → W := ![x0, x1, x2, x3]
  let t12 : List W := if s then [x1, d, x2] else [x1, x2]
  let t13 : List W := if s then [x1, x3] else [x1, d, x3]
  let t : Fin 4 → Fin 4 → List W :=
    ![![[], P', [x0, c, x2], [x0, x3]], ![[], [], t12, t13], ![[], [], [], [x2, x3]],
      ![[], [], [], []]]
  have hpx : ∀ k, pos (x k) = 0 := by
    intro k; fin_cases k <;> simp [pos, x, *, Ne.symm n0c, Ne.symm n1c, Ne.symm n2c, Ne.symm n3c,
      Ne.symm n0d, Ne.symm n1d, Ne.symm n2d, Ne.symm n3d]
  have hx : Function.Injective x := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [x] at hpq ⊢ <;>
      first | exact absurd hpq ‹_› | exact absurd hpq.symm ‹_›
  obtain ⟨ar1, ar2⟩ := kx_arith s
  have hK := mkK4pos (J := J) pos x t kxLo (kxHi s) hx ?_ ?_ (by intro p q k hpq; rw [hpx]; exact ar1 p q k hpq) ar2
  · refine ⟨x, _, hK, fun hdeg => ?_⟩
    have hct : ∀ p q : Fin 4, p < q → (t p q).IsChain J.Adj := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp at hpq
      · exact hP'.2.2
      · simp [t, a0c, ac2]
      · simp [t, a03]
      · cases s <;> simp [t, t12, a12] at a12 ⊢ <;> tauto
      · cases s <;> simp [t, t13, a12] at a12 ⊢ <;> tauto
      · simp [t, a23]
    rcases degen_t ℓ hsym t hct hdeg with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact hl1 e
    · exact hl1 e
    · exact hl2 (by simpa [t, trackLen] using e)
  · intro p q hpq
    fin_cases p <;> fin_cases q <;> simp at hpq
    · exact ⟨hP', hh, hl⟩
    · refine ⟨⟨by simp [t], by simp [t, *, Ne.symm n2c], by simp [t, a0c, ac2]⟩, rfl, rfl⟩
    · refine ⟨⟨by simp [t], by simp [t, *], by simp [t, a03]⟩, rfl, rfl⟩
    · cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at a12
      · refine ⟨⟨by simp [t, t12], by simp [t, t12, *], by simpa [t, t12] using a12.1⟩, rfl, rfl⟩
      · refine ⟨⟨by simp [t, t12], by simp [t, t12, *, Ne.symm n2d],
          by simp [t, t12, a12.1, a12.2.1]⟩, rfl, rfl⟩
    · cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at a12
      · refine ⟨⟨by simp [t, t13], by simp [t, t13, *, Ne.symm n3d],
          by simp [t, t13, a12.2.1, a12.2.2]⟩, rfl, rfl⟩
      · refine ⟨⟨by simp [t, t13], by simp [t, t13, *], by simpa [t, t13] using a12.2.2⟩, rfl, rfl⟩
    · refine ⟨⟨by simp [t], by simp [t, *], by simp [t, a23]⟩, rfl, rfl⟩
  · intro p q hpq z hz
    fin_cases p <;> fin_cases q <;> simp at hpq
    · have := hint z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      obtain ⟨h0, h1, h2, h3, hc, hd⟩ := this
      simp [pos, kxLo, kxHi, hc, hd, h0, h1, h2, h3]
    · simp [t] at hz; subst hz; simp [pos, kxLo, kxHi]
    · simp [t] at hz
    · cases s <;> simp [t, t12] at hz
      subst hz; simp [pos, kxLo, kxHi, Ne.symm ncd]
    · cases s <;> simp [t, t13] at hz
      subst hz; simp [pos, kxLo, kxHi, Ne.symm ncd]
    · simp [t] at hz


theorem outside_path [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (S : Set W) (s1 s2 : W) (hs1 : s1 ∈ S) (hs2 : s2 ∈ S) (h12 : s1 ≠ s2) (w : W) (hw : w ∉ S) :
    ∃ L : List W, ∃ p q : W, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ IsTrackIn J L ∧ L.head? = some p ∧
      L.getLast? = some q ∧ 3 ≤ L.length ∧ ∀ z ∈ L.tail.dropLast, z ∉ S := by
  have hc0 := (hJ.2 ∅ (by simp)).preconnected
  obtain ⟨S0, h0h, h0l, h0n, h0c, -⟩ := list_of_reach (G := J)
    (X := ((↑(∅ : Finset W) : Set W))ᶜ) (u := ⟨w, by simp⟩) (v := ⟨s1, by simp⟩) (hc0 _ _)
  obtain ⟨S2, w', k1, h2h, h2l, hw', hk1, h2n, h2c, -, -, h2i⟩ :=
    first_hit (G := J) Set.univ {w} S _ S0 w s1 rfl h0h h0l rfl hs1 h0n h0c (fun _ _ => trivial)
  simp only [Set.mem_singleton_iff] at hw'
  subst hw'
  have hwk : w' ≠ k1 := fun h => hw (h ▸ hk1)
  have h2out : ∀ z ∈ S2, z ≠ k1 → z ∉ S := by
    intro z hz hne
    rcases mem_trichotomy hz with h | h | h
    · rw [h2h] at h; obtain rfl := Option.some.inj h; exact hw
    · rw [h2l] at h; exact absurd (Option.some.inj h).symm hne
    · exact (h2i z h).2
  obtain ⟨q0, hq0, hq0k⟩ : ∃ q0, q0 ∈ S ∧ q0 ≠ k1 := by
    by_cases h : s1 = k1
    · exact ⟨s2, hs2, fun e => h12 (h.trans e.symm)⟩
    · exact ⟨s1, hs1, h⟩
  have hc1 := (hJ.2 {k1} (by simp)).preconnected
  obtain ⟨S1, h1h, h1l, h1n, h1c, h1X⟩ := list_of_reach (G := J)
    (X := ((↑({k1} : Finset W) : Set W))ᶜ) (u := ⟨w', by simpa using hwk⟩)
    (v := ⟨q0, by simpa using hq0k⟩) (hc1 _ _)
  obtain ⟨S3, a', q, h3h, h3l, ha', hq, h3n, h3c, h3X, -, h3i⟩ :=
    first_hit (G := J) (((↑({k1} : Finset W) : Set W))ᶜ) {z | z ∈ S2 ∧ z ≠ k1}
      {z | z ∈ S ∧ z ≠ k1} _ S1 w' q0 rfl h1h h1l ⟨List.mem_of_mem_head? h2h, hwk⟩ ⟨hq0, hq0k⟩
      h1n h1c h1X
  have hzk : ∀ z ∈ S3, z ≠ k1 := by
    intro z hz; have := h3X z hz; simpa using this
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha'.1
  have hk' : k + 1 < S2.length := by
    by_contra hcon
    apply ha'.2
    have e : S2.length - 1 = k := by omega
    rw [List.getLast?_eq_getElem?, e, List.getElem?_eq_getElem hk] at h2l
    exact Option.some.inj h2l
  have hqS2 : q ∉ S2 := fun h => h2out q h hq.2 hq.1
  have hdisj : ∀ z ∈ S3.tail, z ∉ S2 := by
    intro z hz hz2
    have hzS3 : z ∈ S3 := List.mem_of_mem_tail hz
    rcases mem_trichotomy hzS3 with h | h | h
    · obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hzS3)
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact (List.nodup_cons.mp h3n).1 hz
    · rw [h3l] at h; obtain rfl := Option.some.inj h; exact hqS2 hz2
    · exact (h3i z h).1 ⟨hz2, hzk z hzS3⟩
  obtain ⟨L, hLh, hLl, hLn, hLc, hL3, -, hLi⟩ :=
    join (J := J) S2 S3 k1 q k hk' h2l h3h h3l h2n h3n h2c h3c hdisj hqS2
  refine ⟨L, k1, q, hk1, hq.1, fun e => hq.2 e.symm, ⟨fun e => by simp [e] at hL3, hLn, hLc⟩,
    hLh, hLl, hL3, fun z hz => ?_⟩
  rcases hLi z hz with h | h
  · exact h2out z h.1 h.2
  · intro hzS
    exact (h3i z h).2 ⟨hzS, hzk z (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))⟩


theorem fin3_others : ∀ i : Fin 3, ∃ i2 i3 : Fin 3, i ≠ i2 ∧ i ≠ i3 ∧ i2 ≠ i3 := by decide
theorem fin3_third : ∀ i i' : Fin 3, i ≠ i' → ∃ i'' : Fin 3, i ≠ i'' ∧ i' ≠ i'' := by decide
theorem zmod2_even (x y z : ZMod 2) (h1 : x + z = 1) (h2 : y + z = 1) : x + y ≠ 1 := by
  revert x y z; decide

theorem hint6 {z : W} {a b : Fin 3 → W} (h1 : ∀ k, z ≠ a k) (h2 : ∀ k, z ≠ b k)
    (u1 u2 u3 u4 u5 u6 : W) (hu : ∀ u ∈ [u1, u2, u3, u4, u5, u6], (∃ k, u = a k) ∨ ∃ k, u = b k) :
    z ∉ [u1, u2, u3, u4, u5, u6] := by
  intro hz
  rcases hu z hz with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact h1 k hk
  · exact h2 k hk

theorem opp_lemma [DecidableEq W] {J : SimpleGraph W} (ℓ : W → W → ℕ)
    (hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v) (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (a b : Fin 3 → W) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hadj : ∀ i j, J.Adj (a i) (b j) ∧ ℓ (a i) (b j) = 1) (i j : Fin 3)
    (L : List W) (hL : IsTrackIn J L) (hh : L.head? = some (a i)) (hl : L.getLast? = some (b j))
    (h3 : 3 ≤ L.length) (hint : ∀ z ∈ L.tail.dropLast, (∀ k, z ≠ a k) ∧ (∀ k, z ≠ b k)) :
    ∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T := by
  obtain ⟨i2, i3, n12, n13, n23⟩ := fin3_others i
  obtain ⟨j2, j3, m12, m13, m23⟩ := fin3_others j
  have A := fun p q => (hadj p q).1
  have A' := fun p q => (hadj p q).1.symm
  refine small_k4 ℓ hsym (a i) (b j) (a i3) (b j3) (b j2) (a i2) ?_ L hL hh hl ?_ false
    (A i j2) (A' i3 j2) (A i j3) (A i3 j3) ⟨A' i3 j, A' i2 j, A i2 j3⟩ ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or]
    exact ⟨⟨hab _ _, ha.ne n13, hab _ _, hab _ _, ha.ne n12⟩,
      ⟨(hab _ _).symm, hb.ne m13, hb.ne m12, (hab _ _).symm⟩, ⟨hab _ _, hab _ _, ha.ne n23.symm⟩,
      ⟨hb.ne m23.symm, (hab _ _).symm⟩, (hab _ _).symm, not_false⟩
  · intro z hz
    exact hint6 (hint z hz).1 (hint z hz).2 _ _ _ _ _ _ (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · have := tl_ge ℓ hpos L hL.2.2; omega
  · rw [hsym _ _ (A i3 j2), (hadj i j2).2, (hadj i3 j2).2]; decide

theorem same_lemma [DecidableEq W] {J : SimpleGraph W} (ℓ : W → W → ℕ)
    (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (col : W → ZMod 2) (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2))
    (a b : Fin 3 → W) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hadj : ∀ i j, J.Adj (a i) (b j) ∧ ℓ (a i) (b j) = 1) (i i' : Fin 3)
    (hii : i ≠ i')
    (L : List W) (hL : IsTrackIn J L) (hh : L.head? = some (a i)) (hl : L.getLast? = some (a i'))
    (hint : ∀ z ∈ L.tail.dropLast, (∀ k, z ≠ a k) ∧ (∀ k, z ≠ b k)) :
    ∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T := by
  obtain ⟨i'', n1, n2⟩ := fin3_third i i' hii
  have A := fun p q => (hadj p q).1
  have A' := fun p q => (hadj p q).1.symm
  refine small_k4 ℓ hsym (a i) (a i') (a i'') (b 1) (b 2) (b 0) ?_ L hL hh hl ?_ true
    (A i 2) (A' i'' 2) (A i 1) (A i'' 1) ⟨A i' 0, A' i'' 0, A i' 1⟩ ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or]
    exact ⟨⟨ha.ne hii, ha.ne n1, hab _ _, hab _ _, hab _ _⟩,
      ⟨ha.ne n2, hab _ _, hab _ _, hab _ _⟩, ⟨hab _ _, hab _ _, hab _ _⟩,
      ⟨hb.ne (by decide), hb.ne (by decide)⟩, hb.ne (by decide), not_false⟩
  · intro z hz
    exact hint6 (hint z hz).1 (hint z hz).2 _ _ _ _ _ _ (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro e
    have hp := tl_parity ℓ col hcol L (a i) (a i') hL.2.2 hh hl
    rw [e, Nat.cast_one] at hp
    have h1 : col (a i) + col (b 0) = 1 := by rw [hcol _ _ (A i 0), (hadj i 0).2, Nat.cast_one]
    have h2 : col (a i') + col (b 0) = 1 := by rw [hcol _ _ (A i' 0), (hadj i' 0).2, Nat.cast_one]
    exact zmod2_even _ _ _ h1 h2 hp.symm
  · rw [hsym _ _ (A i'' 2), (hadj i 2).2, (hadj i'' 2).2]; decide


theorem pair_track {J : SimpleGraph W} {u v : W} (h : J.Adj u v) : IsTrackIn J [u, v] :=
  ⟨by simp, by simp [h.ne], by simp [h]⟩

theorem k33_finish [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v)
    (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    (col : W → ZMod 2) (hcol : ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2))
    (a b : Fin 3 → W) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hadj : ∀ i j, J.Adj (a i) (b j) ∧ ℓ (a i) (b j) = 1) :
    (IsK33Graph J ∧ ∀ u v, J.Adj u v → ℓ u v = 1) ∨
      ∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W), IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T := by
  have hab' : ∀ i j, b i ≠ a j := fun i j => (hab j i).symm
  have hadj' : ∀ i j, J.Adj (b i) (a j) ∧ ℓ (b i) (a j) = 1 := fun i j =>
    ⟨(hadj j i).1.symm, by rw [hsym _ _ (hadj j i).1]; exact (hadj j i).2⟩
  let Six : Set W := {z | (∃ k, z = a k) ∨ ∃ k, z = b k}
  have hout : ∀ z, z ∉ Six → (∀ k, z ≠ a k) ∧ (∀ k, z ≠ b k) := by
    intro z hz
    exact ⟨fun k e => hz (Or.inl ⟨k, e⟩), fun k e => hz (Or.inr ⟨k, e⟩)⟩
  by_cases hw : ∃ w, w ∉ Six
  · right
    obtain ⟨w, hw⟩ := hw
    obtain ⟨L, p, q, hp, hq, hpq, hL, hh, hl, h3, hi⟩ :=
      outside_path hJ Six (a 0) (b 0) (Or.inl ⟨0, rfl⟩) (Or.inr ⟨0, rfl⟩) (hab 0 0) w hw
    have hint : ∀ z ∈ L.tail.dropLast, (∀ k, z ≠ a k) ∧ (∀ k, z ≠ b k) :=
      fun z hz => hout z (hi z hz)
    have hintr : ∀ z ∈ L.reverse.tail.dropLast, (∀ k, z ≠ a k) ∧ (∀ k, z ≠ b k) := by
      intro z hz; rw [interior_reverse, List.mem_reverse] at hz; exact hint z hz
    have hLr := isTrackIn_reverse hL
    have hhr : L.reverse.head? = some q := by rw [List.head?_reverse, hl]
    have hlr : L.reverse.getLast? = some p := by rw [List.getLast?_reverse, hh]
    rcases hp with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hq with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · exact same_lemma ℓ hsym col hcol a b ha hb hab hadj i i' (fun e => hpq (e ▸ rfl)) L hL hh hl
        hint
    · exact opp_lemma ℓ hpos hsym a b ha hb hab hadj i j' L hL hh hl h3 hint
    · exact opp_lemma ℓ hpos hsym a b ha hb hab hadj i' j L.reverse hLr hhr hlr (by simpa using h3)
        hintr
    · exact same_lemma ℓ hsym col hcol b a hb ha hab' hadj' j j' (fun e => hpq (e ▸ rfl)) L hL hh
        hl (fun z hz => (hint z hz).symm)
  · push Not at hw
    by_cases hs : ∃ i i', J.Adj (a i) (a i')
    · right
      obtain ⟨i, i', h⟩ := hs
      exact same_lemma ℓ hsym col hcol a b ha hb hab hadj i i' (fun e => h.ne (e ▸ rfl)) _
        (pair_track h) rfl rfl (by simp)
    by_cases hs' : ∃ j j', J.Adj (b j) (b j')
    · right
      obtain ⟨j, j', h⟩ := hs'
      exact same_lemma ℓ hsym col hcol b a hb ha hab' hadj' j j' (fun e => h.ne (e ▸ rfl)) _
        (pair_track h) rfl rfl (by simp)
    push Not at hs hs'
    left
    have hinj : Function.Injective (Sum.elim a b) := by
      intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · exact congrArg _ (ha hxy)
      · exact absurd hxy (hab _ _)
      · exact absurd hxy (hab' _ _)
      · exact congrArg _ (hb hxy)
    have hsurj : Function.Surjective (Sum.elim a b) := by
      intro z
      rcases hw z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr k, rfl⟩
    let E := Equiv.ofBijective _ ⟨hinj, hsurj⟩
    have iso : K33 ≃g J := {
      toEquiv := E
      map_rel_iff' := by
        intro x y
        rcases x with i | j <;> rcases y with i' | j'
        · simp only [K33, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl]
          exact iff_of_false (hs i i') (by simp)
        · simp only [K33, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
            Sum.isLeft_inr, Sum.isRight_inl]
          simp only [and_self, Bool.false_eq_true, or_false, iff_true]; exact (hadj i j').1
        · simp only [K33, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
            Sum.isLeft_inr, Sum.isRight_inl]
          simp only [and_self, Bool.false_eq_true, and_false, false_or, iff_true]
          exact (hadj' j i').1
        · simp only [K33, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr]
          exact iff_of_false (hs' j j') (by simp) }
    refine ⟨⟨iso.symm⟩, fun u v huv => ?_⟩
    rcases hw u with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hw v with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · exact absurd huv (hs i i')
    · exact (hadj i j').2
    · exact (hadj' j i').2
    · exact absurd huv (hs' j j')

end S58aKX


open SPGT StrongPerfectGraph.Main SPGT.S58a S58aLib S58aCA S58aKX

namespace S58aDC
variable {W : Type*}

def Goal [Fintype W] (J : SimpleGraph W) (ℓ : W → W → ℕ) : Prop :=
  (IsK33Graph J ∧ ∀ u v, J.Adj u v → ℓ u v = 1) ∨ IsK4Graph J ∨
    ∃ (φ' : Fin 4 → W) (T' : Fin 4 → Fin 4 → List W), IsK4Sub J φ' T' ∧ ¬ IsDegenK4Sub ℓ T'

/-- a path from an interior vertex of `P` to `Q` avoiding `P ∪ Q` elsewhere -/
theorem no_interior [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (P Q : List W) (hP : IsTrackIn J P) (hQ : IsTrackIn J Q) (hPQ : ∀ z ∈ P, z ∉ Q)
    (h3 : 3 ≤ P.length) :
    ∃ R : List W, ∃ r1 rt : W, IsTrackIn J R ∧ R.head? = some r1 ∧ R.getLast? = some rt ∧
      r1 ∈ P.tail.dropLast ∧ rt ∈ Q ∧ ∀ z ∈ R.tail.dropLast, z ∉ P ∧ z ∉ Q := by
  have hP0 : 0 < P.length := by omega
  set p1 := P[0] with hp1
  set pm := P[P.length - 1] with hpm
  have hz : P[1] ∈ P.tail.dropLast := mem_tail_dropLast P 1 (by omega) (by omega)
  obtain ⟨n1, n2⟩ := ne_of_interior hP.2.1 hz
  have hh : P.head? = some p1 := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hP0]
  have hl : P.getLast? = some pm := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hz1 : P[1] ≠ p1 := fun e => n1 (by rw [hh, e])
  have hz2 : P[1] ≠ pm := fun e => n2 (by rw [hl, e])
  have hQ0 : 0 < Q.length := List.length_pos_iff.mpr hQ.1
  have hq1 : Q[0] ≠ p1 := fun e => hPQ p1 (List.getElem_mem _) (e ▸ List.getElem_mem _)
  have hq2 : Q[0] ≠ pm := fun e => hPQ pm (List.getElem_mem _) (e ▸ List.getElem_mem _)
  have hc := (hJ.2 {p1, pm} (Finset.card_le_two)).preconnected
  obtain ⟨S0, h0h, h0l, h0n, h0c, h0X⟩ := list_of_reach (G := J)
    (X := ((↑({p1, pm} : Finset W) : Set W))ᶜ) (u := ⟨P[1], by simp [hz1, hz2]⟩)
    (v := ⟨Q[0], by simp [hq1, hq2]⟩) (hc _ _)
  obtain ⟨R, r1, rt, hRh, hRl, hr1, hrt, hRn, hRc, hRX, -, hRi⟩ :=
    first_hit (G := J) (((↑({p1, pm} : Finset W) : Set W))ᶜ) {z | z ∈ P.tail.dropLast}
      {z | z ∈ Q} _ S0 _ _ rfl h0h h0l hz (List.getElem_mem _) h0n h0c h0X
  refine ⟨R, r1, rt, ⟨fun e => by simp [e] at hRh, hRn, hRc⟩, hRh, hRl, hr1, hrt, fun z hz => ?_⟩
  obtain ⟨i1, i2⟩ := hRi z hz
  refine ⟨fun hzP => ?_, i2⟩
  have hzX := hRX z (List.mem_of_mem_tail (List.mem_of_mem_dropLast hz))
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hzX
  rcases mem_trichotomy hzP with e | e | e
  · rw [hh] at e; exact hzX.1 (Option.some.inj e).symm
  · rw [hl] at e; exact hzX.2 (Option.some.inj e).symm
  · exact i1 e

theorem from_k33 [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (h : (∃ (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W),
      IsK4Sub J φ T ∧ ¬ IsDegenK4Sub ℓ T) ∨ K33In J ℓ) : Goal J ℓ := by
  obtain ⟨hps, col, hcol⟩ := hℓ
  rcases h with h | ⟨a, b, ha, hb, hab, hadj⟩
  · exact Or.inr (Or.inr h)
  · rcases k33_finish hJ ℓ (fun u v h => (hps u v h).1) (fun u v h => (hps u v h).2) col hcol a b
      ha hb hab hadj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem bridge_case [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (P Q : List W) (hC : Cfg J ℓ P Q) (R : List W)
    (r1 rt : W) (hr1 : r1 ∈ P) (hrt : rt ∈ Q)
    (hR : IsTrackIn J R) (hRh : R.head? = some r1) (hRl : R.getLast? = some rt)
    (hRi : ∀ z ∈ R.tail.dropLast, z ∉ P ∧ z ∉ Q)
    (hRc : ¬ (R.length = 2 ∧ (P.head? = some r1 ∨ P.getLast? = some r1) ∧
      (Q.head? = some rt ∨ Q.getLast? = some rt))) : Goal J ℓ := by
  have hℓ' := hℓ
  obtain ⟨hps, col, hcol⟩ := hℓ'
  exact from_k33 hJ ℓ hℓ (claimB ℓ (fun u v h => (hps u v h).1) (fun u v h => (hps u v h).2) col
    hcol P Q R hC r1 rt hr1 hrt hR hRh hRl hRi hRc)

theorem cfg_interior [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (P Q : List W) (hC : Cfg J ℓ P Q)
    (h3 : 3 ≤ P.length) : Goal J ℓ := by
  obtain ⟨R, r1, rt, hR, hRh, hRl, hr1, hrt, hRi⟩ :=
    no_interior hJ P Q hC.1 hC.2.1 hC.2.2.1 h3
  obtain ⟨n1, n2⟩ := ne_of_interior hC.1.2.1 hr1
  exact bridge_case hJ ℓ hℓ P Q hC R r1 rt (List.mem_of_mem_tail (List.mem_of_mem_dropLast hr1))
    hrt hR hRh hRl hRi (fun ⟨_, h, _⟩ => h.elim n1 n2)

theorem cfg_swap {J : SimpleGraph W} {ℓ : W → W → ℕ} (hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v)
    {P Q : List W} (h : Cfg J ℓ P Q) : Cfg J ℓ Q P := by
  obtain ⟨hP, hQ, hPQ, hm, hn, c11, c1n, cm1, cmn⟩ := h
  refine ⟨hQ, hP, fun z hz hzP => hPQ z hzP hz, hn, hm, ?_, ?_, ?_, ?_⟩
  · exact ⟨c11.1.symm, by rw [hsym _ _ c11.1]; exact c11.2⟩
  · exact ⟨cm1.1.symm, by rw [hsym _ _ cm1.1]; exact cm1.2⟩
  · exact ⟨c1n.1.symm, by rw [hsym _ _ c1n.1]; exact c1n.2⟩
  · exact ⟨cmn.1.symm, by rw [hsym _ _ cmn.1]; exact cmn.2⟩

theorem get0_of_head {L : List W} {x : W} (h : L.head? = some x) (h0 : 0 < L.length) :
    L[0] = x := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at h; exact Option.some.inj h

theorem getl_of_last {L : List W} {x : W} (h : L.getLast? = some x) (h0 : 0 < L.length) :
    L[L.length - 1] = x := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h

theorem cfg_replaceP {J : SimpleGraph W} {ℓ : W → W → ℕ} {P Q : List W} (h : Cfg J ℓ P Q)
    (P' : List W) (hP' : IsTrackIn J P') (hh : P'.head? = P.head?) (hl : P'.getLast? = P.getLast?)
    (hd : ∀ z ∈ P', z ∉ Q) (h2 : 2 ≤ P'.length) : Cfg J ℓ P' Q := by
  obtain ⟨hP, hQ, hPQ, hm, hn, c11, c1n, cm1, cmn⟩ := h
  have e0 : P'[0] = P[0] := get0_of_head (by rw [hh, List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by omega)]) (by omega)
  have e1 : P'[P'.length - 1] = P[P.length - 1] := getl_of_last (by rw [hl,
    List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]) (by omega)
  refine ⟨hP', hQ, hd, h2, hn, ?_, ?_, ?_, ?_⟩
  · rw [e0]; exact c11
  · rw [e0]; exact c1n
  · rw [e1]; exact cm1
  · rw [e1]; exact cmn

theorem inj4 [DecidableEq W] (x0 x1 x2 x3 : W) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) : Function.Injective ![x0, x1, x2, x3] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem k4_iso {J : SimpleGraph W} (f : Fin 4 → W) (hb : Function.Bijective f)
    (hadj : ∀ i j : Fin 4, i < j → J.Adj (f i) (f j)) : IsK4Graph J := by
  let E := Equiv.ofBijective f hb
  have iso : (⊤ : SimpleGraph (Fin 4)) ≃g J := {
    toEquiv := E
    map_rel_iff' := by
      intro x y
      show J.Adj (f x) (f y) ↔ (⊤ : SimpleGraph (Fin 4)).Adj x y
      rw [SimpleGraph.top_adj]
      rcases lt_trichotomy x y with h | rfl | h
      · exact ⟨fun _ => h.ne, fun _ => hadj x y h⟩
      · exact ⟨fun h => absurd h (J.irrefl), fun h => absurd rfl h⟩
      · exact ⟨fun _ => h.ne', fun _ => (hadj y x h).symm⟩ }
  exact ⟨iso.symm⟩


theorem len_ge2 {L : List W} {x y : W} (hh : L.head? = some x) (hl : L.getLast? = some y)
    (hxy : x ≠ y) : 2 ≤ L.length := by
  match L with
  | [] => simp at hh
  | [z] => simp at hh hl; exact absurd (hh.symm.trans hl) hxy
  | _ :: _ :: _ => simp

theorem pp_case [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) {x1 x2 : W} {Q : List W} (hC : Cfg J ℓ [x1, x2] Q)
    (L : List W) (hL : IsTrackIn J L) (hh : L.head? = some x1) (hl : L.getLast? = some x2)
    (h3 : 3 ≤ L.length) (hi : ∀ z ∈ L.tail.dropLast, z ∉ Q) : Goal J ℓ := by
  have hd : ∀ z ∈ L, z ∉ Q := by
    intro z hz
    rcases mem_trichotomy hz with e | e | e
    · rw [hh] at e; obtain rfl := Option.some.inj e; exact hC.2.2.1 _ (by simp)
    · rw [hl] at e; obtain rfl := Option.some.inj e; exact hC.2.2.1 _ (by simp)
    · exact hi z e
  exact cfg_interior hJ ℓ hℓ L Q (cfg_replaceP hC L hL (by rw [hh]; rfl) (by rw [hl]; rfl) hd
    (by omega)) h3

theorem pp_case_rev [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) {x1 x2 : W} {Q : List W} (hC : Cfg J ℓ [x1, x2] Q)
    (L : List W) (hL : IsTrackIn J L) (hh : L.head? = some x2) (hl : L.getLast? = some x1)
    (h3 : 3 ≤ L.length) (hi : ∀ z ∈ L.tail.dropLast, z ∉ Q) : Goal J ℓ :=
  pp_case hJ ℓ hℓ hC L.reverse (isTrackIn_reverse hL) (by rw [List.head?_reverse, hl])
    (by rw [List.getLast?_reverse, hh]) (by simpa using h3)
    (fun z hz => hi z (by rw [interior_reverse, List.mem_reverse] at hz; exact hz))

theorem pq_case [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) {P Q : List W} (hC : Cfg J ℓ P Q)
    (L : List W) (p q : W) (hp : p ∈ P) (hq : q ∈ Q) (hL : IsTrackIn J L)
    (hh : L.head? = some p) (hl : L.getLast? = some q)
    (h3 : 3 ≤ L.length) (hi : ∀ z ∈ L.tail.dropLast, z ∉ P ∧ z ∉ Q) : Goal J ℓ :=
  bridge_case hJ ℓ hℓ P Q hC L p q hp hq hL hh hl hi (fun ⟨e, _, _⟩ => by omega)

theorem qp_case [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) {P Q : List W} (hC : Cfg J ℓ P Q)
    (L : List W) (p q : W) (hp : p ∈ P) (hq : q ∈ Q) (hL : IsTrackIn J L)
    (hh : L.head? = some q) (hl : L.getLast? = some p)
    (h3 : 3 ≤ L.length) (hi : ∀ z ∈ L.tail.dropLast, z ∉ P ∧ z ∉ Q) : Goal J ℓ :=
  pq_case hJ ℓ hℓ hC L.reverse p q hp hq (isTrackIn_reverse hL) (by rw [List.head?_reverse, hl])
    (by rw [List.getLast?_reverse, hh]) (by simpa using h3)
    (fun z hz => hi z (by rw [interior_reverse, List.mem_reverse] at hz; exact hz))

theorem four_case [Fintype W] [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J)
    (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (p1 p2 q1 q2 : W)
    (hC : Cfg J ℓ [p1, p2] [q1, q2]) (L : List W) (p q : W)
    (hp : p = p1 ∨ p = p2 ∨ p = q1 ∨ p = q2) (hq : q = p1 ∨ q = p2 ∨ q = q1 ∨ q = q2)
    (hpq : p ≠ q) (hL : IsTrackIn J L) (hh : L.head? = some p) (hl : L.getLast? = some q)
    (h3 : 3 ≤ L.length) (hi : ∀ z ∈ L.tail.dropLast, ¬ (z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2)) :
    Goal J ℓ := by
  have hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v := fun u v h => (hℓ.1 u v h).2
  have hiP : ∀ z ∈ L.tail.dropLast, z ∉ [p1, p2] := by
    intro z hz hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hi z hz (by tauto)
  have hiQ : ∀ z ∈ L.tail.dropLast, z ∉ [q1, q2] := by
    intro z hz hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hi z hz (by tauto)
  have hiPQ : ∀ z ∈ L.tail.dropLast, z ∉ [p1, p2] ∧ z ∉ [q1, q2] := fun z hz => ⟨hiP z hz, hiQ z hz⟩
  have hC' := cfg_swap hsym hC
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact pp_case hJ ℓ hℓ hC L hL hh hl h3 hiQ
    | exact pp_case_rev hJ ℓ hℓ hC L hL hh hl h3 hiQ
    | exact pp_case hJ ℓ hℓ hC' L hL hh hl h3 hiP
    | exact pp_case_rev hJ ℓ hℓ hC' L hL hh hl h3 hiP
    | (refine pq_case hJ ℓ hℓ hC L _ _ ?_ ?_ hL hh hl h3 hiPQ <;> (simp; done))
    | (refine qp_case hJ ℓ hℓ hC L _ _ ?_ ?_ hL hh hl h3 hiPQ <;> (simp; done))


theorem short_track {J : SimpleGraph W} (ℓ : W → W → ℕ) (hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v)
    (L : List W) (x y : W) (hL : IsTrackIn J L) (hh : L.head? = some x) (hl : L.getLast? = some y)
    (hxy : x ≠ y) (h1 : trackLen ℓ L = 1) : J.Adj x y ∧ ℓ x y = 1 := by
  have h2 := len_ge2 hh hl hxy
  have h3 := tl_ge ℓ hpos L hL.2.2
  have hL2 : L = [x, y] := pair_of_len (by omega) hh hl
  subst hL2
  rw [tl_pair] at h1
  exact ⟨by simpa using hL.2.2, h1⟩

theorem all_four [Fintype W] [DecidableEq W] {J : SimpleGraph W} (p1 p2 q1 q2 : W)
    (h01 : p1 ≠ p2) (h02 : p1 ≠ q1) (h03 : p1 ≠ q2) (h12 : p2 ≠ q1) (h13 : p2 ≠ q2)
    (h23 : q1 ≠ q2) (a01 : J.Adj p1 p2) (a02 : J.Adj p1 q1) (a03 : J.Adj p1 q2)
    (a12 : J.Adj p2 q1) (a13 : J.Adj p2 q2) (a23 : J.Adj q1 q2)
    (hw : ∀ w, w = p1 ∨ w = p2 ∨ w = q1 ∨ w = q2) : IsK4Graph J := by
  refine k4_iso ![p1, p2, q1, q2] ⟨inj4 _ _ _ _ h01 h02 h03 h12 h13 h23, fun w => ?_⟩ ?_
  · rcases hw w with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> assumption

theorem main_dc [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    (hJ : IsThreeConn J) (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (φ : Fin 4 → W)
    (T : Fin 4 → Fin 4 → List W) (hK : IsK4Sub J φ T) (hdeg : IsDegenK4Sub ℓ T) : Goal J ℓ := by
  have hpos : ∀ u v, J.Adj u v → 1 ≤ ℓ u v := fun u v h => (hℓ.1 u v h).1
  have hsym : ∀ u v, J.Adj u v → ℓ v u = ℓ u v := fun u v h => (hℓ.1 u v h).2
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, t1, t2, t3, t4⟩ := hdeg
  obtain ⟨hφ, htr, hint⟩ := hK
  have sh : ∀ u v, u ≠ v → trackLen ℓ (T u v) = 1 → J.Adj (φ u) (φ v) ∧ ℓ (φ u) (φ v) = 1 :=
    fun u v huv h => short_track ℓ hpos _ _ _ (htr u v huv).1 (htr u v huv).2.1
      (htr u v huv).2.2.1 (hφ.ne huv) h
  have s1 := sh a b hab t1
  have s2 := sh b c hbc t2
  have s3 := sh c d hcd t3
  have s4 := sh d a had.symm t4
  obtain ⟨hPt, hPh, hPl, -, hPi⟩ := htr a c hac
  obtain ⟨hQt, hQh, hQl, -, hQi⟩ := htr b d hbd
  set P := T a c with hP
  set Q := T b d with hQ
  have hPQ : ∀ z ∈ P, z ∉ Q := by
    intro z hz hzQ
    have hne : s(a, c) ≠ s(b, d) := by
      rw [Ne, Sym2.eq_iff]; rintro (⟨e, -⟩ | ⟨e, -⟩)
      · exact hab e
      · exact had e
    rcases mem_trichotomy hz with e | e | e
    · rw [hPh] at e; obtain rfl := Option.some.inj e
      rcases mem_trichotomy hzQ with f | f | f
      · rw [hQh] at f; exact hab (hφ (Option.some.inj f).symm)
      · rw [hQl] at f; exact had (hφ (Option.some.inj f).symm)
      · exact hQi _ f ⟨a, rfl⟩
    · rw [hPl] at e; obtain rfl := Option.some.inj e
      rcases mem_trichotomy hzQ with f | f | f
      · rw [hQh] at f; exact hbc (hφ (Option.some.inj f))
      · rw [hQl] at f; exact hcd (hφ (Option.some.inj f).symm)
      · exact hQi _ f ⟨c, rfl⟩
    · exact hint a c b d hac hbd hne z e hzQ
  have hm := len_ge2 hPh hPl (hφ.ne hac)
  have hn := len_ge2 hQh hQl (hφ.ne hbd)
  have eP0 : P[0] = φ a := get0_of_head hPh (by omega)
  have ePm : P[P.length - 1] = φ c := getl_of_last hPl (by omega)
  have eQ0 : Q[0] = φ b := get0_of_head hQh (by omega)
  have eQn : Q[Q.length - 1] = φ d := getl_of_last hQl (by omega)
  have hC : Cfg J ℓ P Q := by
    refine ⟨hPt, hQt, hPQ, hm, hn, ?_, ?_, ?_, ?_⟩
    · rw [eP0, eQ0]; exact s1
    · rw [eP0, eQn]; exact ⟨s4.1.symm, by rw [hsym _ _ s4.1]; exact s4.2⟩
    · rw [ePm, eQ0]; exact ⟨s2.1.symm, by rw [hsym _ _ s2.1]; exact s2.2⟩
    · rw [ePm, eQn]; exact s3
  by_cases hP3 : 3 ≤ P.length
  · exact cfg_interior hJ ℓ hℓ P Q hC hP3
  by_cases hQ3 : 3 ≤ Q.length
  · exact cfg_interior hJ ℓ hℓ Q P (cfg_swap hsym hC) hQ3
  have ePe : P = [φ a, φ c] := pair_of_len (by omega) hPh hPl
  have eQe : Q = [φ b, φ d] := pair_of_len (by omega) hQh hQl
  rw [ePe, eQe] at hC
  have a01 : J.Adj (φ a) (φ c) := by
    have := hPt.2.2; rw [ePe] at this; simpa using this
  have a23 : J.Adj (φ b) (φ d) := by
    have := hQt.2.2; rw [eQe] at this; simpa using this
  by_cases hw : ∃ w, ¬ (w = φ a ∨ w = φ c ∨ w = φ b ∨ w = φ d)
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨L, p, q, hp, hq, hpq, hL, hh, hl, h3, hi⟩ :=
      outside_path hJ {z | z = φ a ∨ z = φ c ∨ z = φ b ∨ z = φ d} (φ a) (φ c) (Or.inl rfl)
        (Or.inr (Or.inl rfl)) (hφ.ne hac) w hw
    exact four_case hJ ℓ hℓ (φ a) (φ c) (φ b) (φ d) hC L p q hp hq hpq hL hh hl h3 hi
  · push Not at hw
    refine Or.inr (Or.inl (all_four (φ a) (φ c) (φ b) (φ d) (hφ.ne hac) (hφ.ne hab) (hφ.ne had)
      (hφ.ne hbc.symm) (hφ.ne hcd) (hφ.ne hbd) a01 s1.1 s4.1.symm s2.1.symm s3.1 a23 ?_))
    intro w
    have := hw w
    tauto

end S58aDC

theorem solution {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    (hJ : IsThreeConn J) (ℓ : W → W → ℕ) (hℓ : IsBipWeight J ℓ) (φ : Fin 4 → W)
    (T : Fin 4 → Fin 4 → List W) (hK : IsK4Sub J φ T) (hdeg : IsDegenK4Sub ℓ T) :
    (IsK33Graph J ∧ ∀ u v, J.Adj u v → ℓ u v = 1) ∨ IsK4Graph J ∨
      ∃ (φ' : Fin 4 → W) (T' : Fin 4 → Fin 4 → List W), IsK4Sub J φ' T' ∧ ¬ IsDegenK4Sub ℓ T' :=
  S58aDC.main_dc J hJ ℓ hℓ φ T hK hdeg
