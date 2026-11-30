-- Prove2me | solution 1 for SPGT.S58q.overshadowed_rungs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:45.431671+00:00
-- url     : https://prove2.me/submissions/66e71c7d-2ef9-4d3a-838d-9d3bc3ce704e

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph
theorem S9b_interior_iff {W : Type*} (p : List W) (hnd : p.Nodup) (hl : 2 ≤ p.length) (a b : W)
    (ha : p.head? = some a) (hb : p.getLast? = some b) (z : W) :
    z ∈ p.tail.dropLast ↔ z ∈ p ∧ z ≠ a ∧ z ≠ b := by
  rcases p with _ | ⟨x, t⟩
  · simp at hl
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have ht : t ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] := by
      rcases List.eq_nil_or_concat t with h | ⟨t', y, h⟩
      · exact absurd h ht
      · exact ⟨t', y, by simpa using h⟩
    have hy : y = b := by
      rw [← List.cons_append, List.getLast?_append] at hb; simpa using hb
    subst hy
    simp only [List.tail_cons, List.dropLast_concat]
    have hnd' := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    simp only [List.mem_append, List.mem_singleton, not_or] at hnd'
    obtain ⟨⟨hxt, hxy⟩, -, -, hdis⟩ := hnd'
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · intro hz
      refine ⟨Or.inr (Or.inl hz), fun h => hxt (h ▸ hz), fun h => ?_⟩
      exact hdis z hz y (by simp) h
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact h1
      · exact absurd h1 h3

theorem S9b_tel_cons_cons {W : Type*} (x y : W) (r : List W) :
    trackEdgeList (x :: y :: r) = s(x, y) :: trackEdgeList (y :: r) := by
  simp [trackEdgeList]

theorem S9b_mem_tel {W : Type*} :
    ∀ (p : List W) (t : ℕ) (a b : W), p[t]? = some a → p[t + 1]? = some b →
      s(a, b) ∈ trackEdgeList p
  | [], t, a, b, h, _ => by simp at h
  | [x], t, a, b, _, h => by simp at h
  | x :: y :: r, 0, a, b, h1, h2 => by
      simp at h1 h2; subst h1; subst h2; rw [S9b_tel_cons_cons]; simp
  | x :: y :: r, t + 1, a, b, h1, h2 => by
      rw [S9b_tel_cons_cons]
      exact List.mem_cons_of_mem _ (S9b_mem_tel (y :: r) t a b (by simpa using h1) (by simpa using h2))

theorem S9b_of_mem_tel {W : Type*} :
    ∀ (p : List W) (e : Sym2 W), e ∈ trackEdgeList p →
      ∃ t a b, p[t]? = some a ∧ p[t + 1]? = some b ∧ e = s(a, b)
  | [], e, h => by simp [trackEdgeList] at h
  | [x], e, h => by simp [trackEdgeList] at h
  | x :: y :: r, e, h => by
      rw [S9b_tel_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, x, y, by simp, by simp, h⟩
      · obtain ⟨t, a, b, h1, h2, h3⟩ := S9b_of_mem_tel (y :: r) e h
        exact ⟨t + 1, a, b, by simpa using h1, by simpa using h2, h3⟩

theorem S9b_chain_adj {V : Type*} (H : SimpleGraph V) (p : List V) (hc : p.IsChain H.Adj)
    (t : ℕ) (a b : V) (h1 : p[t]? = some a) (h2 : p[t + 1]? = some b) : H.Adj a b := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
  have := List.isChain_iff_getElem.mp hc t ht
  rw [List.getElem?_eq_getElem (by omega)] at h1
  rw [List.getElem?_eq_getElem ht] at h2
  simp only [Option.some.injEq] at h1 h2
  rwa [← h1, ← h2]

theorem S9b_rev_idx {W : Type*} (p : List W) (t : ℕ) (a b : W) (h1 : p.reverse[t]? = some a)
    (h2 : p.reverse[t + 1]? = some b) :
    ∃ t', p[t']? = some b ∧ p[t' + 1]? = some a := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at h2; simp at h2
  rw [List.getElem?_reverse (by omega)] at h1
  rw [List.getElem?_reverse ht] at h2
  refine ⟨p.length - 1 - (t + 1), h2, ?_⟩
  have : p.length - 1 - (t + 1) + 1 = p.length - 1 - t := by omega
  rw [this]; exact h1

theorem S9b_len2 {W : Type*} (p : List W) (a b : W) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : a ≠ b) : 2 ≤ p.length := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem S9s_lg_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : H.lineGraph ↪g G)
    (x y : H.edgeSet) : G.Adj (e x) (e y) ↔ x ≠ y ∧ ∃ v, v ∈ (x : Sym2 W) ∧ v ∈ (y : Sym2 W) := by
  rw [e.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
theorem S9d_track {W' U : Type*} (J : SimpleGraph W') (H : SimpleGraph U) (φ : W' → U)
    (P : W' → W' → List U) (hS : IsSubdivisionVia J H φ P) (u v : W') (huv : J.Adj u v) :
    (∀ t t', t < (P u v).length → t' < (P u v).length →
        (P u v).getD t (φ u) = (P u v).getD t' (φ u) → t = t') ∧
    (∀ t, t + 1 < (P u v).length → H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u))) ∧
    2 ≤ (P u v).length ∧ (P u v).getD 0 (φ u) = φ u ∧
    (P u v).getD ((P u v).length - 1) (φ u) = φ v ∧
    (∀ z, z ∈ P u v ↔ ∃ t, t < (P u v).length ∧ (P u v).getD t (φ u) = z) := by
  have hp := hS.2.1 u v huv
  have hl : 2 ≤ (P u v).length :=
    S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  refine ⟨?_, ?_, hl, ?_, ?_, ?_⟩
  · intro t t' ht ht' h
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h
    exact (hp.1.2.1.getElem_inj_iff).mp h
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
    exact List.isChain_iff_getElem.mp hp.1.2.2 t ht
  · have := hp.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · have := hp.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · intro z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
      exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
    · rintro ⟨t, ht, rfl⟩
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
theorem S9d_fin2 (x y z : Fin 2) (h : x ≠ y) : x = z ↔ y ≠ z := by
  revert x y z; decide
theorem S9d_parity {U : Type*} (H : SimpleGraph U) (col : H.Coloring (Fin 2)) (pf : ℕ → U) (L : ℕ)
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) :
    ∀ t, t < L → (col (pf t) = col (pf 0) ↔ Even t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : col (pf t) ≠ col (pf (t + 1)) := col.valid (hadj t ht)
    rw [Nat.even_add_one, ← h1]
    exact (S9d_fin2 _ _ _ (Ne.symm h2)).trans (by tauto)

section
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
noncomputable def S9s_ed (H : SimpleGraph W) (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) : H.edgeSet :=
  if h : t + 1 < L then ⟨s(pf t, pf (t + 1)), hadj t h⟩ else ⟨s(pf 0, pf 1), hadj 0 (by omega)⟩
theorem S9s_ed_val (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) (ht : t + 1 < L) :
    ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) = s(pf t, pf (t + 1)) := by
  simp [S9s_ed, ht]
theorem S9s_ed_adj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L) :
    G.Adj (e (S9s_ed H pf L hadj hL t)) (e (S9s_ed H pf L hadj hL t')) ↔ (t + 1 = t' ∨ t' + 1 = t) := by
  rw [S9s_lg_adj]
  have hv : ∀ v, v ∈ ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) ∧
      v ∈ ((S9s_ed H pf L hadj hL t' : H.edgeSet) : Sym2 W) ↔
      (v = pf t ∨ v = pf (t + 1)) ∧ (v = pf t' ∨ v = pf (t' + 1)) := by
    intro v; rw [S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht']; simp
  simp only [hv]
  have hI := fun a b (ha : a < L) (hb : b < L) => (hinj a b ha hb)
  constructor
  · rintro ⟨hne, v, h1 | h1, h2 | h2⟩ <;> subst h1
    · exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        hI t t' (by omega) (by omega) h2]) hne
    · have := hI t (t' + 1) (by omega) (by omega) h2; omega
    · have := hI (t + 1) t' (by omega) (by omega) h2; omega
    · have := hI (t + 1) (t' + 1) (by omega) (by omega) h2
      exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        show t = t' by omega]) hne
  · rintro (h | h)
    · refine ⟨fun hh => ?_, pf (t + 1), Or.inr rfl, Or.inl (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
      rcases this with h3 | h3
      · have := hI t t' (by omega) (by omega) h3; omega
      · have := hI t (t' + 1) (by omega) (by omega) h3; omega
    · refine ⟨fun hh => ?_, pf t, Or.inl rfl, Or.inr (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t' ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, iff_true] at this
      rcases this with h3 | h3
      · have := hI t' t (by omega) (by omega) h3; omega
      · have := hI t' (t + 1) (by omega) (by omega) h3; omega
theorem S9s_ed_inj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L)
    (h : e (S9s_ed H pf L hadj hL t) = e (S9s_ed H pf L hadj hL t')) : t = t' := by
  have h2 := e.injective h
  rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at h2
  have := congrArg (fun s => pf t ∈ s) h2
  simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
  rcases this with h3 | h3
  · exact hinj t t' (by omega) (by omega) h3
  · have h4 := hinj t (t' + 1) (by omega) (by omega) h3
    subst h4
    have := congrArg (fun s => pf (t' + 1 + 1) ∈ s) h2
    simp only [Sym2.mem_iff, or_true, eq_iff_iff, true_iff] at this
    rcases this with h5 | h5
    · have := hinj _ _ (by omega) (by omega) h5; omega
    · have := hinj _ _ (by omega) (by omega) h5; omega
end

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph

section bridge
variable {W U V : Type*} {G : SimpleGraph V} {H : SimpleGraph U}

noncomputable def S9A_gV (H : SimpleGraph U) (e : H.lineGraph ↪g G) (d : V) (x : Sym2 U) : V :=
  open Classical in if h : x ∈ H.edgeSet then e ⟨x, h⟩ else d

theorem S9A_gV_eq (e : H.lineGraph ↪g G) (d : V) (x : Sym2 U) (h : x ∈ H.edgeSet) :
    S9A_gV H e d x = e ⟨x, h⟩ := by unfold S9A_gV; exact dif_pos h

noncomputable def S9A_R (H : SimpleGraph U) (e : H.lineGraph ↪g G) (d : V) (φ : W → U)
    (P : W → W → List U) (u v : W) : List V :=
  (List.range ((P u v).length - 1)).map
    (fun t => S9A_gV H e d s((P u v).getD t (φ u), (P u v).getD (t + 1) (φ u)))

theorem S9A_R_len (e : H.lineGraph ↪g G) (d : V) (φ : W → U) (P : W → W → List U) (u v : W) :
    (S9A_R H e d φ P u v).length = (P u v).length - 1 := by
  simp [S9A_R]

theorem S9A_path (e : H.lineGraph ↪g G) (d : V) (pf : ℕ → U) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) :
    IsInducedPath G ((List.range (L - 1)).map (fun t => S9A_gV H e d s(pf t, pf (t + 1)))) := by
  have hg : ∀ t, t + 1 < L → S9A_gV H e d s(pf t, pf (t + 1)) = e (S9s_ed H pf L hadj hL t) := by
    intro t ht
    rw [S9A_gV_eq e d _ (hadj t ht)]
    congr 1; apply Subtype.ext; rw [S9s_ed_val _ _ _ _ _ ht]
  refine ⟨by simp; omega, ?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy h
    simp only [List.mem_range] at hx hy
    rw [hg x (by omega), hg y (by omega)] at h
    exact S9s_ed_inj e pf L hinj hadj hL x y (by omega) (by omega) h
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [hg _ (by omega), hg _ (by omega)]
    exact S9s_ed_adj e pf L hinj hadj hL i j (by omega) (by omega)

variable {J : SimpleGraph W} {φ : W → U} {P : W → W → List U}

theorem S9A_R_edge (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) (y : V) (hy : y ∈ S9A_R H e d φ P u v) :
    ∃ t, t + 1 < (P u v).length ∧ ∃ hab : H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u)),
      y = e ⟨s((P u v).getD t (φ u), (P u v).getD (t + 1) (φ u)), hab⟩ := by
  obtain ⟨-, hadj, -, -, -, -⟩ := S9d_track J H φ P hS u v huv
  simp only [S9A_R, List.mem_map, List.mem_range] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, by omega, hadj t (by omega), S9A_gV_eq e d _ _⟩

theorem S9A_endpt (hS : IsSubdivisionVia J H φ P) {u v : W} (huv : J.Adj u v) (c : U)
    (hc : c ∈ P u v) (hni : c ∉ (P u v).tail.dropLast) : c = φ u ∨ c = φ v := by
  have hp := hS.2.1 u v huv
  have hl := S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  by_contra h
  have h' := not_or.mp h
  exact hni ((S9b_interior_iff _ hp.1.2.1 hl _ _ hp.2.1 hp.2.2.1 c).mpr ⟨hc, h'.1, h'.2⟩)

theorem S9A_common (hS : IsSubdivisionVia J H φ P) {u v w x : W} (huv : J.Adj u v)
    (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) (c : U) (h1 : c ∈ P u v) (h2 : c ∈ P w x) :
    (c = φ u ∨ c = φ v) ∧ (c = φ w ∨ c = φ x) :=
  ⟨S9A_endpt hS huv c h1 (fun h => hS.2.2.1 u v w x huv hwx hne c h h2),
   S9A_endpt hS hwx c h2 (fun h => hS.2.2.1 w x u v hwx huv (Ne.symm hne) c h h1)⟩

theorem S9A_sym (hinj : Function.Injective φ) {u v w x : W} (a b : U) (hab : a ≠ b)
    (ha1 : a = φ u ∨ a = φ v) (hb1 : b = φ u ∨ b = φ v)
    (ha2 : a = φ w ∨ a = φ x) (hb2 : b = φ w ∨ b = φ x) : s(u, v) = s(w, x) := by
  rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
    simp only [hinj.eq_iff, ne_eq] at h1 h2 hab <;> subst_vars <;> simp_all [Sym2.eq_swap]

theorem S9A_mem_track (hS : IsSubdivisionVia J H φ P) {u v : W} (huv : J.Adj u v) (t : ℕ)
    (ht : t < (P u v).length) : (P u v).getD t (φ u) ∈ P u v :=
  ((S9d_track J H φ P hS u v huv).2.2.2.2.2 _).mpr ⟨t, ht, rfl⟩

theorem S9A_disj (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w x : W}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) (y : V)
    (hy1 : y ∈ S9A_R H e d φ P u v) (hy2 : y ∈ S9A_R H e d φ P w x) : False := by
  obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy1
  obtain ⟨t', ht', hab', h⟩ := S9A_R_edge hS e d hwx _ hy2
  have hE := congrArg Subtype.val (e.injective h)
  simp only at hE
  set a := (P u v).getD t (φ u)
  set b := (P u v).getD (t + 1) (φ u)
  have hma : a ∈ P w x := by
    have : a ∈ s((P w x).getD t' (φ w), (P w x).getD (t' + 1) (φ w)) := by rw [← hE]; simp
    rcases Sym2.mem_iff.mp this with h3 | h3 <;> rw [h3]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  have hmb : b ∈ P w x := by
    have : b ∈ s((P w x).getD t' (φ w), (P w x).getD (t' + 1) (φ w)) := by rw [← hE]; simp
    rcases Sym2.mem_iff.mp this with h3 | h3 <;> rw [h3]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  obtain ⟨ha1, ha2⟩ := S9A_common hS huv hwx hne a (S9A_mem_track hS huv t (by omega)) hma
  obtain ⟨hb1, hb2⟩ := S9A_common hS huv hwx hne b (S9A_mem_track hS huv (t + 1) ht) hmb
  exact hne (S9A_sym hS.1 a b hab.ne ha1 hb1 ha2 hb2)

theorem S9A_nonadj (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w x : W}
    (huv : J.Adj u v) (hwx : J.Adj w x) (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x)
    (y : V) (hy : y ∈ S9A_R H e d φ P u v) (z : V) (hz : z ∈ S9A_R H e d φ P w x) :
    ¬ G.Adj y z := by
  obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy
  obtain ⟨t', ht', hab', rfl⟩ := S9A_R_edge hS e d hwx z hz
  rw [S9s_lg_adj]
  rintro ⟨-, c, hc1, hc2⟩
  simp only at hc1 hc2
  have hne : s(u, v) ≠ s(w, x) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact h1 h5
    · exact h2 h5
  have hm1 : c ∈ P u v := by
    rcases Sym2.mem_iff.mp hc1 with h5 | h5 <;> rw [h5]
    · exact S9A_mem_track hS huv t (by omega)
    · exact S9A_mem_track hS huv (t + 1) ht
  have hm2 : c ∈ P w x := by
    rcases Sym2.mem_iff.mp hc2 with h5 | h5 <;> rw [h5]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  obtain ⟨hA, hB⟩ := S9A_common hS huv hwx hne c hm1 hm2
  rcases hA with rfl | rfl <;> rcases hB with h5 | h5 <;> have h6 := hS.1 h5 <;> simp_all

theorem S9A_R_rev (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) : S9A_R H e d φ P v u = (S9A_R H e d φ P u v).reverse := by
  have hrev : P v u = (P u v).reverse := (hS.2.1 u v huv).2.2.2.1
  obtain ⟨-, -, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
  apply List.ext_getElem
  · simp [S9A_R_len, hrev]
  · intro t h1 h2
    rw [List.getElem_reverse]
    simp only [S9A_R_len, hrev, List.length_reverse] at h1 h2
    simp only [S9A_R, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 1
    rw [hrev, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_reverse, List.getElem_reverse, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega), Sym2.eq_swap]
    congr 2 <;> omega

theorem S9A_head (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) : (S9A_R H e d φ P u v).head? =
      some (S9A_gV H e d s((P u v).getD 0 (φ u), (P u v).getD 1 (φ u))) := by
  obtain ⟨-, -, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [S9A_R_len]; omega)]
  simp [S9A_R]

theorem S9A_shared (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w : W}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) (y : V) (hy : y ∈ S9A_R H e d φ P u v)
    (z : V) (hz : z ∈ S9A_R H e d φ P u w) :
    (G.Adj y z ↔ (S9A_R H e d φ P u v).head? = some y ∧ (S9A_R H e d φ P u w).head? = some z) := by
  have hne : s(u, v) ≠ s(u, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h5⟩ | ⟨h5, h6⟩
    · exact hvw h5
    · exact huv.ne h6.symm
  obtain ⟨hi1, hadj1, hl1, h01, -, -⟩ := S9d_track J H φ P hS u v huv
  obtain ⟨hi2, hadj2, hl2, h02, -, -⟩ := S9d_track J H φ P hS u w huw
  rw [S9A_head hS e d huv, S9A_head hS e d huw]
  constructor
  · intro hadj
    obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy
    obtain ⟨t', ht', hab', rfl⟩ := S9A_R_edge hS e d huw z hz
    rw [S9s_lg_adj] at hadj
    obtain ⟨-, c, hc1, hc2⟩ := hadj
    simp only at hc1 hc2
    have hm1 : c ∈ P u v := by
      rcases Sym2.mem_iff.mp hc1 with h5 | h5 <;> rw [h5]
      · exact S9A_mem_track hS huv t (by omega)
      · exact S9A_mem_track hS huv (t + 1) ht
    have hm2 : c ∈ P u w := by
      rcases Sym2.mem_iff.mp hc2 with h5 | h5 <;> rw [h5]
      · exact S9A_mem_track hS huw t' (by omega)
      · exact S9A_mem_track hS huw (t' + 1) ht'
    obtain ⟨hA, hB⟩ := S9A_common hS huv huw hne c hm1 hm2
    have hc : c = φ u := by
      rcases hA with h5 | h5
      · exact h5
      rcases hB with h6 | h6
      · exact h6
      · exact absurd (hS.1 (h5.symm.trans h6)) hvw
    have ht0 : t = 0 := by
      rcases Sym2.mem_iff.mp hc1 with h5 | h5
      · exact hi1 t 0 (by omega) (by omega) (by rw [← h5, hc, h01])
      · have := hi1 (t + 1) 0 ht (by omega) (by rw [← h5, hc, h01]); omega
    have ht0' : t' = 0 := by
      rcases Sym2.mem_iff.mp hc2 with h5 | h5
      · exact hi2 t' 0 (by omega) (by omega) (by rw [← h5, hc, h02])
      · have := hi2 (t' + 1) 0 ht' (by omega) (by rw [← h5, hc, h02]); omega
    subst ht0 ht0'
    exact ⟨by rw [S9A_gV_eq e d _ hab], by rw [S9A_gV_eq e d _ hab']⟩
  · rintro ⟨hy', hz'⟩
    simp only [Option.some.injEq] at hy' hz'
    subst hy' hz'
    have e1 := S9A_gV_eq e d s((P u v).getD 0 (φ u), (P u v).getD 1 (φ u)) (hadj1 0 (by omega))
    have e2 := S9A_gV_eq e d s((P u w).getD 0 (φ u), (P u w).getD 1 (φ u)) (hadj2 0 (by omega))
    rw [e1, e2, S9s_lg_adj]
    refine ⟨fun h => ?_, φ u, ?_, ?_⟩
    rotate_left
    · exact Sym2.mem_iff.mpr (Or.inl h01.symm)
    · exact Sym2.mem_iff.mpr (Or.inl h02.symm)
    apply S9A_disj hS e d huv huw hne _ hy
    rw [e1, h, ← e2]; exact hz

theorem S9A_parity (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V)
    (col : H.Coloring (Fin 2)) :
    ∃ cj : W → ZMod 2, ∀ u v, J.Adj u v →
      cj u + cj v = ((S9A_R H e d φ P u v).length : ZMod 2) := by
  refine ⟨fun u => ((col (φ u)).val : ZMod 2), fun u v huv => ?_⟩
  obtain ⟨-, hadj, hl, h0, hL, -⟩ := S9d_track J H φ P hS u v huv
  have hp := S9d_parity H col (fun t => (P u v).getD t (φ u)) _ hadj ((P u v).length - 1)
    (by omega)
  simp only [hL, h0] at hp
  rw [S9A_R_len, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  have ha := (col (φ u)).isLt
  have hb := (col (φ v)).isLt
  rw [Fin.ext_iff, Nat.even_iff] at hp
  by_cases hc : (col (φ v)).val = (col (φ u)).val
  · have := hp.mp hc; omega
  · have : ¬ ((P u v).length - 1) % 2 = 0 := fun h => hc (hp.mpr h)
    omega

theorem S9A_isApp (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V)
    (col : H.Coloring (Fin 2)) : SPGT.IsAppearance J G (S9A_R H e d φ P) := by
  refine ⟨fun u v huv => ⟨?_, S9A_R_rev hS e d huv⟩, ?_, ?_, ?_, S9A_parity hS e d col⟩
  · obtain ⟨hi, hadj, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
    exact S9A_path e d _ _ hi hadj hl
  · intro u v w x huv hwx hne y hy hy'
    exact S9A_disj hS e d huv hwx hne y hy hy'
  · intro u v w x huv hwx h1 h2 h3 h4 y hy z hz
    exact S9A_nonadj hS e d huv hwx h1 h2 h3 h4 y hy z hz
  · intro u v w huv huw hvw y hy z hz
    exact S9A_shared hS e d huv huw hvw y hy z hz

end bridge

theorem S9A_lg_emb {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β} (ψ : α → β)
    (hψ : Function.Injective ψ) (hadj : ∀ a b, A.Adj a b → B.Adj (ψ a) (ψ b)) :
    Nonempty (A.lineGraph ↪g B.lineGraph) := by
  have hmem : ∀ x : Sym2 α, x ∈ A.edgeSet → Sym2.map ψ x ∈ B.edgeSet := by
    intro x
    induction x using Sym2.ind with
    | h a b => intro h; simpa using hadj a b h
  let f : A.edgeSet → B.edgeSet := fun x => ⟨Sym2.map ψ x, hmem x x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Sym2.map.injective hψ (congrArg Subtype.val h)
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro x y
  simp only [Function.Embedding.coeFn_mk, SimpleGraph.lineGraph_adj_iff_exists]
  rw [hf.ne_iff]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨w, h1, h2⟩
    simp only [f, Sym2.mem_map] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, hab⟩ := h2
    rw [hψ hab] at hb
    exact ⟨a, ha, hb⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨ψ w, Sym2.mem_map.mpr ⟨w, h1, rfl⟩, Sym2.mem_map.mpr ⟨w, h2, rfl⟩⟩



open StrongPerfectGraph.LineGraph

namespace S58qF

theorem mem_tel {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  unfold trackEdgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simp [List.getElem_zip]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(p[i], p[i + 1]), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]

theorem mem_tel_rev {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p.reverse ↔ e ∈ trackEdgeList p := by
  rw [mem_tel, mem_tel]
  simp only [List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega

theorem mem_of_tel {U : Type*} {p : List U} {a b : U} (h : s(a, b) ∈ trackEdgeList p) :
    a ∈ p ∧ b ∈ p := by
  obtain ⟨i, hi, he⟩ := (mem_tel p _).1 h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _⟩

theorem mem_tail_dropLast {U : Type*} (p : List U) (z : U) :
    z ∈ p.tail.dropLast ↔ ∃ (i : ℕ) (h : i + 1 < p.length), 0 < i ∧ p[i] = z := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simp
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨i - 1, by simp; omega, ?_⟩
    simp only [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega


theorem deg3 {W : Type*} [Fintype W] (J : SimpleGraph W) (hJ : IsThreeConnected J) (w : W) :
    ∃ a b c, J.Adj w a ∧ J.Adj w b ∧ J.Adj w c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  let N : Finset W := Finset.univ.filter (J.Adj w)
  by_cases hN : 2 < N.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hN
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  · exfalso
    have hc := hJ.1
    rw [Nat.card_eq_fintype_card] at hc
    have hcard : (insert w N).card < Fintype.card W := by
      have := Finset.card_insert_le w N; omega
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert w N) (t := Finset.univ) (by simpa using hcard)
    rw [Finset.mem_insert, not_or] at hz
    have hS : ((N : Set W)).ncard ≤ 2 := by rw [Set.ncard_coe_finset]; omega
    have hconn := hJ.2 _ hS
    have hw : w ∈ ((N : Set W))ᶜ := by simp [N]
    have hz' : z ∈ ((N : Set W))ᶜ := by simpa using hz.2
    obtain ⟨p⟩ := hconn.preconnected ⟨w, hw⟩ ⟨z, hz'⟩
    cases p with
    | nil => exact hz.1 rfl
    | @cons _ v _ h _ =>
      rw [SimpleGraph.comap_adj] at h
      have := v.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ,
        true_and] at this
      exact this (by simpa using h)

section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U} {P : W → W → List U}
  (hS : IsSubdivisionVia J H φ P)
include hS

theorem int_of_mem {u v : W} (huv : J.Adj u v) {z : U} (hz : z ∈ P u v) (hr : z ∉ Set.range φ) :
    z ∈ (P u v).tail.dropLast := by
  obtain ⟨hnd, hadj, hl, h0, hL, -⟩ := S9d_track J H φ P hS u v huv
  have hp := hS.2.1 u v huv
  rw [S9b_interior_iff _ hp.1.2.1 hl (φ u) (φ v) hp.2.1 hp.2.2.1]
  exact ⟨hz, fun h => hr ⟨u, h.symm⟩, fun h => hr ⟨v, h.symm⟩⟩

theorem int_not_range {u v : W} (huv : J.Adj u v) {z : U} (hz : z ∈ (P u v).tail.dropLast) :
    z ∉ Set.range φ := (hS.2.1 u v huv).2.2.2.2 z hz


theorem int_edge {u v : W} (huv : J.Adj u v) {z b : U} (hz : z ∈ (P u v).tail.dropLast)
    (hzb : H.Adj z b) : s(z, b) ∈ trackEdgeList (P u v) := by
  obtain ⟨w, x, hwx, he⟩ := hS.2.2.2.2 z b hzb
  have hzw := (mem_of_tel he).1
  by_cases hs : s(u, v) = s(w, x)
  · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2; exact he
    · subst h1 h2; rw [(hS.2.1 u v huv).2.2.2.1] at he; exact (mem_tel_rev _ _).1 he
  · exact absurd hzw (hS.2.2.1 u v w x huv hwx hs z hz)

theorem int_nonbranch {u v : W} (huv : J.Adj u v) {z : U} (hz : z ∈ (P u v).tail.dropLast) :
    ¬ IsBranchVertex H z := by
  classical
  rintro ⟨s, hs3, hsadj⟩
  have hnd := (hS.2.1 u v huv).1.2.1
  obtain ⟨k, hk, hk0, rfl⟩ := (mem_tail_dropLast _ _).1 hz
  set p := P u v with hp
  have hsub : s ⊆ {p[k + 1], p[k - 1]} := by
    intro b hb
    have he := int_edge hS huv hz (hsadj b hb)
    obtain ⟨i, hi, he⟩ := (mem_tel p _).1 he
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : k = i := (hnd.getElem_inj_iff).mp h1
      subst this; exact Or.inl h2
    · have : k = i + 1 := (hnd.getElem_inj_iff).mp h1
      subst this; right; simp only [h2, Nat.add_sub_cancel]
  have := Finset.card_le_card hsub
  have := Finset.card_insert_le (p[k + 1]) {p[k - 1]}
  simp at this
  omega

theorem second_inj {w a b : W} (ha : J.Adj w a) (hb : J.Adj w b)
    (h : (P w a).getD 1 (φ w) = (P w b).getD 1 (φ w)) : a = b := by
  by_contra hab
  obtain ⟨-, -, hla, -, hLa, hmema⟩ := S9d_track J H φ P hS w a ha
  obtain ⟨-, -, hlb, -, hLb, hmemb⟩ := S9d_track J H φ P hS w b hb
  have hne : s(w, a) ≠ s(w, b) := by
    intro h'; rcases Sym2.eq_iff.mp h' with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact hab h2
    · exact ha.ne h2.symm
  set z := (P w a).getD 1 (φ w)
  have hza : z ∈ P w a := (hmema z).2 ⟨1, by omega, rfl⟩
  have hzb : z ∈ P w b := (hmemb z).2 ⟨1, by omega, h.symm⟩
  by_cases h2a : (P w a).length = 2
  · have hz : z = φ a := by rw [← hLa, h2a]
    by_cases h2b : (P w b).length = 2
    · have hz' : z = φ b := by rw [h, ← hLb, h2b]
      exact hab (hS.1 (hz.symm.trans hz'))
    · have hint : z ∈ (P w b).tail.dropLast := by
        rw [mem_tail_dropLast]
        refine ⟨1, by omega, by omega, ?_⟩
        rw [h]; exact (List.getD_eq_getElem _ _ (by omega)).symm
      exact int_not_range hS hb hint ⟨a, hz.symm⟩
  · have hint : z ∈ (P w a).tail.dropLast := by
      rw [mem_tail_dropLast]
      refine ⟨1, by omega, by omega, ?_⟩
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    exact hS.2.2.1 w a w b ha hb hne z hint hzb

theorem phi_branch [Fintype W] (hJ : IsThreeConnected J) (w : W) : IsBranchVertex H (φ w) := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := deg3 J hJ w
  let g : W → U := fun x => (P w x).getD 1 (φ w)
  have hadj : ∀ x, J.Adj w x → H.Adj (φ w) (g x) := by
    intro x hx
    obtain ⟨-, hadj, hl, h0, -, -⟩ := S9d_track J H φ P hS w x hx
    have := hadj 0 (by omega)
    rwa [h0] at this
  refine ⟨{g a, g b, g c}, ?_, ?_⟩
  · rw [Finset.card_eq_three.mpr ⟨g a, g b, g c, fun h => hab (second_inj hS ha hb h),
      fun h => hac (second_inj hS ha hc h), fun h => hbc (second_inj hS hb hc h), rfl⟩]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hadj a ha
    · exact hadj b hb
    · exact hadj c hc


theorem branch_track [Fintype W] (hJ : IsThreeConnected J) {B : List U} (hB : IsBranch H B)
    (hlen : 4 ≤ B.length) :
    ∃ u v, J.Adj u v ∧ B.head? = some (φ u) ∧ B.getLast? = some (φ v) ∧
      B.length = (P u v).length := by
  obtain ⟨⟨hne, hnd, hch⟩, hint, hmax⟩ := hB
  have hadjB : ∀ i (h : i + 1 < B.length), H.Adj B[i] B[i + 1] :=
    fun i h => List.isChain_iff_getElem.mp hch i h
  have hintB : ∀ i (h : i < B.length), 0 < i → i + 1 < B.length → ¬ IsBranchVertex H B[i] :=
    fun i h h0 h1 => hint _ ((mem_tail_dropLast _ _).2 ⟨i, h1, h0, rfl⟩)
  obtain ⟨u, v, huv, he0⟩ := hS.2.2.2.2 _ _ (hadjB 0 (by omega))
  have hall : ∀ i (h : i + 1 < B.length), s(B[i], B[i + 1]) ∈ trackEdgeList (P u v) := by
    intro i
    induction i with
    | zero => intro h; exact he0
    | succ i ih =>
      intro h
      have hprev := ih (by omega)
      have hm : B[i + 1] ∈ P u v := (mem_of_tel hprev).2
      have hr : B[i + 1] ∉ Set.range φ := by
        rintro ⟨c, hc⟩
        exact hintB (i + 1) (by omega) (by omega) (by omega) (hc ▸ phi_branch hS hJ c)
      exact int_edge hS huv (int_of_mem hS huv hm hr) (hadjB (i + 1) h)
  have hmemB : ∀ z ∈ B, z ∈ P u v := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    by_cases hk1 : k + 1 < B.length
    · exact (mem_of_tel (hall k hk1)).1
    · have := (mem_of_tel (hall (k - 1) (by omega))).2
      have e : k - 1 + 1 = k := by omega
      simp only [e] at this
      exact this
  have hTE : trackEdges B ⊆ trackEdges (P u v) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := (mem_tel B e).1 he
    exact hall i hi
  have hPB := hmax (P u v) (hS.2.1 u v huv).1 (fun z hz => int_nonbranch hS huv hz) hmemB hTE
  have hndP := (hS.2.1 u v huv).1.2.1
  have hL : B.length = (P u v).length :=
    le_antisymm (hnd.subperm hmemB).length_le (hndP.subperm hPB).length_le
  have hb1 : B.head? = some B[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  have hb2 : B.getLast? = some B[B.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have h12 : B[0] ≠ B[B.length - 1] := by
    intro h; have := (hnd.getElem_inj_iff).mp h; omega
  have hend : ∀ c, φ c ∈ P u v → φ c = B[0] ∨ φ c = B[B.length - 1] := by
    intro c hc
    by_contra hcon
    rw [not_or] at hcon
    have hin : φ c ∈ B.tail.dropLast :=
      (S9b_interior_iff B hnd (by omega) _ _ hb1 hb2 _).2 ⟨hPB _ hc, hcon.1, hcon.2⟩
    exact hint _ hin (phi_branch hS hJ c)
  obtain ⟨hnd', -, hl2, h0, hLst, hmemP⟩ := S9d_track J H φ P hS u v huv
  have hu := hend u ((hmemP _).2 ⟨0, by omega, h0⟩)
  have hv := hend v ((hmemP _).2 ⟨_, by omega, hLst⟩)
  have huv' : φ u ≠ φ v := fun h => huv.ne (hS.1 h)
  rcases hu with hu | hu
  · have hv' : φ v = B[B.length - 1] := hv.resolve_left (fun h => huv' (hu.trans h.symm))
    exact ⟨u, v, huv, by rw [hb1, hu], by rw [hb2, hv'], hL⟩
  · have hv' : φ v = B[0] := hv.resolve_right (fun h => huv' (hu.trans h.symm))
    refine ⟨v, u, huv.symm, by rw [hb1, hv'], by rw [hb2, hu], ?_⟩
    rw [(hS.2.1 u v huv).2.2.2.1, List.length_reverse, hL]

theorem appN_bound {V : Type*} [Finite V] {G : SimpleGraph V} (e : H.lineGraph ↪g G) (x : V) (c : W)
    (hsub : {f : H.edgeSet | f.1 ∈ H.incidenceSet (φ c) ∧ ¬ G.Adj x (e f)}.Subsingleton) :
    {y | y ∈ SPGT.appN J (S9A_R H e x φ P) c ∧ ¬ G.Adj x y}.ncard ≤ 1 := by
  have key : ∀ y, y ∈ SPGT.appN J (S9A_R H e x φ P) c → ¬ G.Adj x y →
      ∃ f : H.edgeSet, f.1 ∈ H.incidenceSet (φ c) ∧ ¬ G.Adj x (e f) ∧ e f = y := by
    rintro y ⟨w, hcw, hy⟩ hxy
    rw [S9A_head hS e x hcw] at hy
    obtain ⟨-, hadj, hl, h0, -, -⟩ := S9d_track J H φ P hS c w hcw
    have ha := hadj 0 (by omega)
    rw [h0] at ha
    rw [h0] at hy
    have hm : s(φ c, (P c w).getD (0 + 1) (φ c)) ∈ H.edgeSet := ha
    rw [S9A_gV_eq e x _ hm] at hy
    have hy' := Option.some.inj hy
    refine ⟨⟨_, hm⟩, ⟨hm, Sym2.mem_mk_left _ _⟩, ?_, hy'⟩
    rw [hy']; exact hxy
  apply (Set.ncard_le_one_iff_subsingleton).2
  rintro y1 ⟨hy1, hx1⟩ y2 ⟨hy2, hx2⟩
  obtain ⟨f1, hf1, hn1, rfl⟩ := key y1 hy1 hx1
  obtain ⟨f2, hf2, hn2, rfl⟩ := key y2 hy2 hx2
  rw [hsub ⟨hf1, hn1⟩ ⟨hf2, hn2⟩]

end
end S58qF

open S58qF in
theorem overshadowed_rungs_pf {W V U : Type*} [Fintype W] [Fintype V] [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : StrongPerfectGraph.LineGraph.IsThreeConnected J)
    (H : SimpleGraph U) (hsub : StrongPerfectGraph.LineGraph.IsSubdivision J H) (hbip : H.IsBipartite)
    (e : H.lineGraph ↪g G) (hov : StrongPerfectGraph.LineGraph.IsOvershadowed H G e) :
    ∃ R : W → W → List V, SPGT.IsAppearance J G R ∧ SPGT.IsOvershadowed J G R := by
  classical
  obtain ⟨φ, P, hS⟩ := hsub
  obtain ⟨col⟩ := hbip
  obtain ⟨B, hB, hodd, h3, b₁, b₂, hb1, hb2, x, hs1, hs2⟩ := hov
  obtain ⟨c₁, c₂, hc, hh, hl, hlen⟩ := branch_track hS hJ hB (by omega)
  rw [hh] at hb1
  rw [hl] at hb2
  cases Option.some.inj hb1
  cases Option.some.inj hb2
  refine ⟨S9A_R H e x φ P, S9A_isApp hS e x col, c₁, c₂, hc, ?_, ?_, x,
    appN_bound hS e x c₁ hs1, appN_bound hS e x c₂ hs2⟩
  · rw [S9A_R_len, ← hlen]; exact hodd
  · rw [S9A_R_len, ← hlen]; exact h3

theorem solution {W V U : Type*} [Fintype W] [Fintype V] [Fintype U]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : StrongPerfectGraph.LineGraph.IsThreeConnected J)
    (H : SimpleGraph U) (hsub : StrongPerfectGraph.LineGraph.IsSubdivision J H) (hbip : H.IsBipartite)
    (e : H.lineGraph ↪g G) (hov : StrongPerfectGraph.LineGraph.IsOvershadowed H G e) :
    ∃ R : W → W → List V, SPGT.IsAppearance J G R ∧ SPGT.IsOvershadowed J G R :=
  overshadowed_rungs_pf G J hJ H hsub hbip e hov
