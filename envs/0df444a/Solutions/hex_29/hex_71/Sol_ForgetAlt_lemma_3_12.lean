-- Prove2me | solution 1 for ForgetAlt.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:10.283557+00:00
-- url     : https://prove2.me/submissions/d2a74473-52bd-4ea7-ac7e-f5743e1f9193

import Mathlib
import Definitions.hex_d9.hex_47.Def_ForgetAlt_ABT
namespace ForgetAlt.IKYA
open BergeMatching.Core SimpleGraph
section general
variable {W : Type} {H : SimpleGraph W} (S : Set (Sym2 W))
def AltOff : ∀ {u v : W}, ℕ → H.Walk u v → Prop
  | _, _, _, .nil => True
  | u, _, c, .cons (v := v) _ q => (s(u, v) ∈ S ↔ c % 2 = 1) ∧ AltOff (c + 1) q
variable {S}
theorem altOff_nil {u : W} (c : ℕ) : AltOff S c (Walk.nil : H.Walk u u) := trivial
theorem altOff_cons {u v w : W} (h : H.Adj u v) (q : H.Walk v w) (c : ℕ) :
    AltOff S c (Walk.cons h q) ↔ (s(u, v) ∈ S ↔ c % 2 = 1) ∧ AltOff S (c + 1) q := Iff.rfl
theorem altOff_congr {u v : W} (p : H.Walk u v) {c c' : ℕ} (hc : c % 2 = c' % 2) :
    AltOff S c p ↔ AltOff S c' p := by
  induction p generalizing c c' with
  | nil => exact Iff.rfl
  | cons h q ih =>
    rw [altOff_cons, altOff_cons, hc, ih (c := c + 1) (c' := c' + 1) (by omega)]
theorem altOff_append {u v w : W} (p : H.Walk u v) (q : H.Walk v w) (c : ℕ) :
    AltOff S c (p.append q) ↔ AltOff S c p ∧ AltOff S (c + p.length) q := by
  induction p generalizing c with
  | nil => simp [AltOff]
  | cons h p ih =>
    rw [Walk.cons_append, altOff_cons, altOff_cons, ih, Walk.length_cons]
    have : c + 1 + p.length = c + (p.length + 1) := by omega
    rw [this, and_assoc]
theorem altOff_concat {u v w : W} (p : H.Walk u v) (h : H.Adj v w) (c : ℕ) :
    AltOff S c (p.concat h) ↔ AltOff S c p ∧ (s(v, w) ∈ S ↔ (c + p.length) % 2 = 1) := by
  rw [Walk.concat_eq_append, altOff_append, altOff_cons]
  simp [AltOff]
theorem altOff_reverse {u v : W} (p : H.Walk u v) (c : ℕ) :
    AltOff S c p.reverse ↔ AltOff S (c + p.length + 1) p := by
  induction p generalizing c with
  | nil => simp [AltOff]
  | @cons a b _ h q ih =>
    rw [Walk.reverse_cons, altOff_append, ih, altOff_cons, Walk.length_reverse, Walk.length_cons]
    simp only [AltOff]
    rw [Sym2.eq_swap]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨?_, (altOff_congr q (by omega)).1 h1⟩
      rw [h2]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨(altOff_congr q (by omega)).1 h2, ?_, trivial⟩
      rw [h1]; omega
theorem altOff_of_chain {u v : W} (p : H.Walk u v) (c : ℕ)
    (hch : p.edges.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)))
    (hhd : ∀ e ∈ p.edges.head?, e ∈ S ↔ c % 2 = 1) : AltOff S c p := by
  induction p generalizing c with
  | nil => trivial
  | @cons a b _ h q ih =>
    refine ⟨hhd _ (by simp), ih (c + 1) ?_ ?_⟩
    · rw [Walk.edges_cons] at hch
      exact hch.tail
    · intro e he
      rw [Walk.edges_cons] at hch
      cases hq : q.edges with
      | nil => simp [hq] at he
      | cons e' es =>
        rw [hq] at hch he
        simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at he
        subst he
        have h1 := hhd s(a, b) (by simp)
        have h2 := (List.isChain_cons_cons.1 hch).1
        rw [← not_iff_not, ← h2, h1]
        omega
theorem chain_of_altOff {u v : W} (p : H.Walk u v) (c : ℕ) (h : AltOff S c p) :
    p.edges.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)) := by
  induction p generalizing c with
  | nil => simp
  | @cons a b _ hab q ih =>
    obtain ⟨h1, h2⟩ := h
    rw [Walk.edges_cons]
    have ihq := ih (c + 1) h2
    cases q with
    | nil => simp
    | @cons b' d _ hbd q' =>
      rw [Walk.edges_cons] at ihq ⊢
      refine List.IsChain.cons_cons ?_ ihq
      obtain ⟨h3, -⟩ := h2
      rw [h1, h3]; omega
theorem isAlternatingWrt_iff_of_head {u v : W} (p : H.Walk u v)
    (hhd : ∀ e ∈ p.edges.head?, e ∉ S) :
    IsAlternatingWrt S p ↔ p.IsTrail ∧ AltOff S 0 p := by
  constructor
  · rintro ⟨ht, hch⟩
    exact ⟨ht, altOff_of_chain p 0 hch (fun e he => by simp [hhd e he])⟩
  · rintro ⟨ht, ha⟩
    exact ⟨ht, chain_of_altOff p 0 ha⟩
theorem isAlternatingWrt_altOff {u v : W} (p : H.Walk u v) (h : IsAlternatingWrt S p) :
    ∃ c, AltOff S c p := by
  by_cases hh : ∃ e ∈ p.edges.head?, e ∈ S
  · obtain ⟨e0, he0, hS0⟩ := hh
    refine ⟨1, altOff_of_chain p _ h.2 (fun e he => ?_)⟩
    rw [Option.mem_def] at he he0; rw [he] at he0; cases he0; simp [hS0]
  · refine ⟨0, altOff_of_chain p _ h.2 (fun e he => ?_)⟩
    simp only [Nat.zero_mod, zero_ne_one, iff_false]
    exact fun hS => hh ⟨e, he, hS⟩
theorem exists_decomp_of_dart {u v : W} (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) :
    ∃ (p1 : H.Walk u d.fst) (p2 : H.Walk d.snd v), p = p1.append (Walk.cons d.adj p2) := by
  induction p with
  | nil => simp at hd
  | @cons a b c h q ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨Walk.nil, q, rfl⟩
    · obtain ⟨p1, p2, rfl⟩ := ih hd
      exact ⟨Walk.cons h p1, p2, rfl⟩
theorem last_entry {u v : W} (T : Set W) (p : H.Walk u v) (hv : v ∈ T) :
    (∀ w ∈ p.support, w ∈ T) ∨
      ∃ (y z : W) (p1 : H.Walk u y) (h : H.Adj y z) (p2 : H.Walk z v),
        p = p1.append (Walk.cons h p2) ∧ y ∉ T ∧ ∀ w ∈ p2.support, w ∈ T := by
  induction p with
  | nil => left; simpa using hv
  | @cons a b c h q ih =>
    rcases ih hv with hq | ⟨y, z, p1, h', p2, rfl, hy, hp2⟩
    · by_cases ha : a ∈ T
      · left; intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ha
        · exact hq w hw
      · right; exact ⟨a, b, Walk.nil, h, q, rfl, ha, hq⟩
    · right; exact ⟨y, z, Walk.cons h p1, h', p2, rfl, hy, hp2⟩
end general
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
abbrev EG (G : SimpleGraph V) (M : G.Subgraph) := extGraph G M
abbrev EM (G : SimpleGraph V) (M : G.Subgraph) := extMatching G M
def AP {x : ExtV V} (p : (extGraph G M).Walk .f x) : Prop :=
  p.IsPath ∧ AltOff (extMatching G M) 0 p
theorem f_edge_not_mem {y : ExtV V} : s(ExtV.f, y) ∉ extMatching G M := by
  rintro (⟨a, b, -, h⟩ | ⟨u, -, h⟩) <;> simp at h
theorem isAltPath_iff_AP {x : ExtV V} (p : (extGraph G M).Walk .f x) :
    IsAltPath (extMatching G M) p ↔ AP p := by
  have hhd : ∀ e ∈ p.edges.head?, e ∉ extMatching G M := by
    intro e he
    cases p with
    | nil => simp at he
    | cons h q =>
      simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact f_edge_not_mem
  unfold IsAltPath AP
  rw [isAlternatingWrt_iff_of_head p hhd]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h1.isTrail, h3⟩⟩
theorem rho_eq_odd_iff (e : Sym2 (ExtV V)) : rho G M e = .odd ↔ e ∈ extMatching G M := by
  unfold rho; split_ifs with h <;> simp [h]
theorem parityOf_eq_odd_iff (k : ℕ) : parityOf k = .odd ↔ k % 2 = 1 := by
  unfold parityOf; split_ifs with h <;> simp [h]
theorem rho_eq_parityOf_iff (e : Sym2 (ExtV V)) (k : ℕ) :
    rho G M e = parityOf k ↔ (e ∈ extMatching G M ↔ k % 2 = 1) := by
  rw [← rho_eq_odd_iff, ← parityOf_eq_odd_iff]
  cases rho G M e <;> cases parityOf k <;> simp
theorem parityOf_eq_iff (a b : ℕ) : parityOf a = parityOf b ↔ a % 2 = b % 2 := by
  unfold parityOf; split_ifs <;> simp <;> omega
theorem parity_ne_flip (θ : Parity) : θ ≠ θ.flip := by cases θ <;> simp [Parity.flip]
theorem flip_flip (θ : Parity) : θ.flip.flip = θ := by cases θ <;> rfl
theorem parityOf_succ (k : ℕ) : parityOf (k + 1) = (parityOf k).flip := by
  unfold parityOf Parity.flip; split_ifs <;> first | rfl | omega
theorem parity_eq_or (θ : Parity) (θ' : Parity) (h : θ ≠ θ') : θ' = θ.flip := by
  cases θ <;> cases θ' <;> simp_all [Parity.flip]
theorem AP.isPath {x : ExtV V} {p : (extGraph G M).Walk .f x} (h : AP p) : p.IsPath := h.1
theorem AP_append_left {x y : ExtV V} {p : (extGraph G M).Walk .f x}
    {q : (extGraph G M).Walk x y} (h : AP (p.append q)) : AP p :=
  ⟨h.1.of_append_left, ((altOff_append p q 0).1 h.2).1⟩
theorem AP_concat_iff {x y : ExtV V} (p : (extGraph G M).Walk .f x) (h : (extGraph G M).Adj x y) :
    AP (p.concat h) ↔ AP p ∧ y ∉ p.support ∧ rho G M s(x, y) = parityOf p.length := by
  unfold AP
  rw [altOff_concat, rho_eq_parityOf_iff, Walk.isPath_def, Walk.isPath_def, Walk.support_concat]
  rw [List.nodup_append]
  simp only [zero_add, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, List.mem_singleton, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, fun hy => h2 y hy y rfl rfl, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨h1, fun a ha b hb hab => h2 (by subst hb; subst hab; exact ha)⟩, h3, h4⟩
theorem AP_nil : AP (Walk.nil : (extGraph G M).Walk .f .f) := ⟨Walk.IsPath.nil, trivial⟩
theorem iInf_attain {ι : Sort*} {P : ι → Prop} (g : ι → ℕ)
    (h : (⨅ (i : ι) (_ : P i), (g i : ℕ∞)) < ⊤) :
    ∃ i, P i ∧ (g i : ℕ∞) = ⨅ (i : ι) (_ : P i), (g i : ℕ∞) := by
  have hne : ∃ n, ∃ i, P i ∧ g i = n := by
    by_contra hc
    push Not at hc
    apply (lt_irrefl (⊤ : ℕ∞))
    calc (⊤ : ℕ∞) = ⨅ (i : ι) (_ : P i), (g i : ℕ∞) := by
            symm; apply le_antisymm le_top
            refine le_iInf fun i => le_iInf fun hi => ?_
            exact absurd rfl (hc (g i) i hi)
      _ < ⊤ := h
  classical
  obtain ⟨i, hi, hgi⟩ := Nat.find_spec hne
  refine ⟨i, hi, le_antisymm ?_ (iInf₂_le i hi)⟩
  refine le_iInf fun j => le_iInf fun hj => ?_
  rw [hgi]; exact_mod_cast Nat.find_min' hne ⟨j, hj, rfl⟩
theorem dist_def' (θ : Parity) (x : ExtV V) :
    dist G M θ x = ⨅ (p : (extGraph G M).Walk .f x) (_ : AP p ∧ parityOf p.length = θ),
      (p.length : ℕ∞) := by
  unfold dist
  congr 1; funext p
  rw [isAltPath_iff_AP]
theorem dist_le {θ : Parity} {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hθ : parityOf p.length = θ) : dist G M θ x ≤ p.length := by
  rw [dist_def']; exact iInf₂_le p ⟨hp, hθ⟩
theorem dist_attain {θ : Parity} {x : ExtV V} (h : dist G M θ x < ⊤) :
    ∃ p : (extGraph G M).Walk .f x, AP p ∧ parityOf p.length = θ ∧
      (p.length : ℕ∞) = dist G M θ x := by
  rw [dist_def'] at h ⊢
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := iInf_attain (fun p : (extGraph G M).Walk .f x => p.length) h
  exact ⟨p, h1, h2, h3⟩
theorem dist_parity {θ : Parity} {x : ExtV V} {n : ℕ} (h : dist G M θ x = n) : parityOf n = θ := by
  obtain ⟨p, -, h2, h3⟩ := dist_attain (θ := θ) (x := x) (by rw [h]; exact ENat.natCast_lt_top n)
  rw [h] at h3; norm_cast at h3; rw [← h3]; exact h2
theorem distA_le_dist (θ : Parity) (x : ExtV V) : distA G M x ≤ dist G M θ x := by
  cases θ
  · exact min_le_left _ _
  · exact min_le_right _ _
theorem dist_le_distB (θ : Parity) (x : ExtV V) : dist G M θ x ≤ distB G M x := by
  cases θ
  · exact le_max_left _ _
  · exact le_max_right _ _
theorem distA_le_length {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p) :
    distA G M x ≤ p.length :=
  (distA_le_dist _ x).trans (dist_le p hp rfl)
theorem dist_alpha (x : ExtV V) : dist G M (alpha G M x) x = distA G M x := by
  unfold alpha distA
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.1 h)).symm
theorem dist_beta (x : ExtV V) : dist G M (beta G M x) x = distB G M x := by
  unfold beta alpha distB
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.1 h)).symm
theorem dist_odd_ne_even {x : ExtV V} (h : dist G M .odd x < ⊤) : dist G M .odd x ≠ dist G M .even x := by
  intro he
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  have h1 := dist_parity (G := G) (M := M) (θ := .odd) (x := x) hn.symm
  have h2 := dist_parity (G := G) (M := M) (θ := .even) (x := x) (he ▸ hn.symm)
  rw [h1] at h2; cases h2
theorem distA_lt_distB {x : ExtV V} (h : distA G M x < ⊤) : distA G M x < distB G M x := by
  unfold distA distB at *
  rcases lt_trichotomy (dist G M .odd x) (dist G M .even x) with hl | he | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le]; exact hl
  · exfalso
    rw [he, min_self] at h
    exact dist_odd_ne_even (he ▸ h) he
  · rw [min_eq_right hl.le, max_eq_left hl.le]; exact hl
theorem parity_eq_alpha {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hl : (p.length : ℕ∞) = distA G M x) : parityOf p.length = alpha G M x := by
  by_contra hne
  have h1 : parityOf p.length = beta G M x := parity_eq_or _ _ (Ne.symm hne)
  have h2 := dist_le p hp h1
  rw [dist_beta] at h2
  have h3 : distA G M x < ⊤ := hl ▸ ENat.natCast_lt_top _
  have := distA_lt_distB h3
  rw [← hl] at this
  exact absurd (lt_of_lt_of_le this h2) (lt_irrefl _)
theorem exists_prefix {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hw : w ∈ p.support) :
    ∃ (q : (extGraph G M).Walk .f w) (r : (extGraph G M).Walk w x), p = q.append r := by
  classical
  exact ⟨p.takeUntil w hw, p.dropUntil w hw, (p.take_spec hw).symm⟩
theorem length_append_pos {x w y : ExtV V} (q : (extGraph G M).Walk x w)
    (r : (extGraph G M).Walk w y) (hne : w ≠ y) : q.length < (q.append r).length := by
  rw [Walk.length_append]
  have : r.length ≠ 0 := fun h0 => hne (Walk.eq_of_length_eq_zero h0)
  omega
theorem distA_le_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) : distA G M w ≤ p.length := by
  obtain ⟨q, r, rfl⟩ := exists_prefix p hw
  refine (distA_le_length q (AP_append_left hp)).trans ?_
  rw [Walk.length_append]; exact_mod_cast Nat.le_add_right _ _
theorem distA_lt_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) (hne : w ≠ x) : distA G M w < p.length := by
  obtain ⟨q, r, rfl⟩ := exists_prefix p hw
  refine (distA_le_length q (AP_append_left hp)).trans_lt ?_
  exact_mod_cast length_append_pos q r hne
theorem dist_odd_f : dist G M .odd (.f : ExtV V) = ⊤ := by
  rw [dist_def']
  refine le_antisymm le_top (le_iInf fun p => le_iInf fun ⟨hp, hpar⟩ => ?_)
  have : p.length = 0 := by
    have := hp.1
    cases p with
    | nil => rfl
    | cons h q =>
      exfalso
      have hm : (ExtV.f : ExtV V) ∈ q.support := q.end_mem_support
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at this
      exact this.1 hm
  rw [this] at hpar; cases hpar
theorem dist_even_f : dist G M .even (.f : ExtV V) = 0 := by
  apply le_antisymm _ (by simp)
  have := dist_le (G := G) (M := M) (θ := .even) Walk.nil AP_nil rfl
  simpa using this
theorem distB_f : distB G M (.f : ExtV V) = ⊤ := by
  unfold distB; rw [dist_odd_f]; simp
theorem vlevelV_eq (x : ExtV V) : vlevelV G M x = dist G M .odd x + dist G M .even x := by
  unfold vlevelV distA distB
  rcases le_total (dist G M .odd x) (dist G M .even x) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]
theorem vlevelE_mk (y z : ExtV V) :
    vlevelE G M s(y, z) = dist G M (rho G M s(y, z)) y + dist G M (rho G M s(y, z)) z + 1 := rfl
theorem hlevelE_mk (y z : ExtV V) :
    hlevelE G M s(y, z) = max (dist G M (rho G M s(y, z)) y) (dist G M (rho G M s(y, z)) z) := rfl
theorem level_of_ne_top {e : Sym2 (ExtV V)} (h : vlevelE G M e ≠ ⊤) :
    level G M e = ((toLex ((vlevelE G M e).toNat, (hlevelE G M e).toNat) : ℕ ×ₗ ℕ) :
      WithTop (ℕ ×ₗ ℕ)) := by
  unfold level; rw [if_neg h]
theorem level_of_top {e : Sym2 (ExtV V)} (h : vlevelE G M e = ⊤) : level G M e = ⊤ := by
  unfold level; rw [if_pos h]
theorem hlevelE_ne_top {e : Sym2 (ExtV V)} (h : vlevelE G M e ≠ ⊤) : hlevelE G M e ≠ ⊤ := by
  induction e using Sym2.ind with
  | _ y z =>
    rw [vlevelE_mk] at h; rw [hlevelE_mk]
    have h1 : dist G M (rho G M s(y, z)) y ≠ ⊤ := fun h' => h (by simp [h'])
    have h2 : dist G M (rho G M s(y, z)) z ≠ ⊤ := fun h' => h (by simp [h'])
    exact max_ne_top h1 h2
theorem vlevelE_le_of_level_le {a b : Sym2 (ExtV V)} (h : level G M a ≤ level G M b) :
    vlevelE G M a ≤ vlevelE G M b := by
  by_cases hb : vlevelE G M b = ⊤
  · rw [hb]; exact le_top
  by_cases ha : vlevelE G M a = ⊤
  · rw [level_of_top ha, level_of_ne_top hb] at h
    exact absurd h (by simp)
  rw [level_of_ne_top ha, level_of_ne_top hb, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h
  have : (vlevelE G M a).toNat ≤ (vlevelE G M b).toNat := by
    rcases h with h | ⟨h, -⟩ <;> omega
  rwa [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb, Nat.cast_le]
theorem level_lt_of_vlevelE_lt {a b : Sym2 (ExtV V)} (h : vlevelE G M a < vlevelE G M b) :
    level G M a < level G M b := by
  have ha : vlevelE G M a ≠ ⊤ := ne_top_of_lt h
  by_cases hb : vlevelE G M b = ⊤
  · rw [level_of_top hb, level_of_ne_top ha]; exact WithTop.coe_lt_top _
  rw [level_of_ne_top ha, level_of_ne_top hb, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  left
  rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb, Nat.cast_lt] at h
  exact h
theorem level_lt_of_eq_hlevel_lt {a b : Sym2 (ExtV V)} (hv : vlevelE G M a = vlevelE G M b)
    (hb : vlevelE G M b ≠ ⊤) (hh : hlevelE G M a < hlevelE G M b) :
    level G M a < level G M b := by
  have ha : vlevelE G M a ≠ ⊤ := hv ▸ hb
  rw [level_of_ne_top ha, level_of_ne_top hb, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  right
  refine ⟨by rw [hv], ?_⟩
  have h1 := hlevelE_ne_top ha
  have h2 := hlevelE_ne_top hb
  rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, Nat.cast_lt] at hh
  exact hh
end ForgetAlt.IKYA
namespace ForgetAlt.IKYA
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem altOff_start_even {W : Type} {H : SimpleGraph W} {S : Set (Sym2 W)} {a b : W}
    (p : H.Walk a b) (hab : a ≠ b) (c : ℕ) (hp : AltOff S c p) (ha : ∀ e, a ∈ e → e ∉ S) :
    c % 2 = 0 := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h q =>
    have h1 := hp.1
    have : ¬ (c % 2 = 1) := fun hc => ha _ (Sym2.mem_mk_left _ _) (h1.2 hc)
    omega
def liftG : {a b : V} → G.Walk a b → (extGraph G M).Walk (.orig a) (.orig b)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (show (extGraph G M).Adj (.orig _) (.orig _) from h) (liftG p)
theorem length_liftG {a b : V} (w : G.Walk a b) : (liftG (M := M) w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h p ih => simp [liftG, ih]
theorem support_liftG {a b : V} (w : G.Walk a b) :
    (liftG (M := M) w).support = w.support.map ExtV.orig := by
  induction w with
  | nil => rfl
  | cons h p ih => simp [liftG, ih]
theorem isPath_liftG {a b : V} (w : G.Walk a b) (hw : w.IsPath) : (liftG (M := M) w).IsPath := by
  rw [Walk.isPath_def, support_liftG]
  exact hw.support_nodup.map (fun x y h => by cases h; rfl)
theorem orig_mem_extMatching_iff (a b : V) :
    s(ExtV.orig a, ExtV.orig b) ∈ extMatching G M ↔ s(a, b) ∈ M.edgeSet := by
  constructor
  · rintro (⟨a', b', hM, he⟩ | ⟨u, -, he⟩)
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; exact hM
      · cases h1; cases h2; exact hM.symm
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · intro h
    exact Or.inl ⟨a, b, h, rfl⟩
theorem altOff_liftG {a b : V} (w : G.Walk a b) (c : ℕ) :
    AltOff (extMatching G M) c (liftG (M := M) w) ↔ AltOff M.edgeSet c w := by
  induction w generalizing c with
  | nil => exact Iff.rfl
  | cons h q ih =>
    show (s(ExtV.orig _, ExtV.orig _) ∈ extMatching G M ↔ _) ∧ AltOff _ (c + 1) (liftG q) ↔ _
    rw [ih, orig_mem_extMatching_iff]; rfl
def liftW {a b : V} (ha : IsNeutral M a) (w : G.Walk a b) : (extGraph G M).Walk .f (.orig b) :=
  Walk.cons (show (extGraph G M).Adj .f (.aux a) from ha)
    (Walk.cons (show (extGraph G M).Adj (.aux a) (.orig a) from ⟨rfl, ha⟩) (liftG w))
theorem length_liftW {a b : V} (ha : IsNeutral M a) (w : G.Walk a b) :
    (liftW ha w).length = w.length + 2 := by
  simp [liftW, length_liftG]
theorem AP_liftW {a b : V} (ha : IsNeutral M a) (w : G.Walk a b) (hw : w.IsPath)
    (halt : AltOff M.edgeSet 0 w) : AP (liftW ha w) := by
  refine ⟨?_, ?_⟩
  · unfold liftW
    have hm : (liftG (M := M) w).IsPath := isPath_liftG w hw
    refine (hm.cons ?_).cons ?_
    · rw [support_liftG]; simp
    · rw [Walk.support_cons, support_liftG]; simp
  · unfold liftW
    show (_ ↔ _) ∧ (_ ↔ _) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
    · simp only [zero_add, Nat.one_mod, iff_true]; exact Or.inr ⟨a, ha, rfl⟩
    · rw [altOff_liftG]; exact (altOff_congr w (by norm_num)).1 halt
theorem neutral_not_mem {a : V} (ha : IsNeutral M a) : ∀ e, a ∈ e → e ∉ M.edgeSet :=
  fun e hae he => ha e he hae
theorem aug_facts {u v : V} (X : G.Walk u v) (hX : IsAugPath M X) :
    AltOff M.edgeSet 0 X ∧ X.length % 2 = 1 := by
  obtain ⟨⟨hp, halt⟩, huv, hu, hv⟩ := hX
  obtain ⟨c, hc⟩ := isAlternatingWrt_altOff X halt
  have hc0 := altOff_start_even X huv c hc (neutral_not_mem hu)
  have h0 : AltOff M.edgeSet 0 X := (altOff_congr X (by omega)).1 hc
  refine ⟨h0, ?_⟩
  have hr : AltOff M.edgeSet (X.length + 1) X.reverse := by
    rw [altOff_reverse]; exact (altOff_congr X (by omega)).1 h0
  have := altOff_start_even X.reverse (Ne.symm huv) _ hr (neutral_not_mem hv)
  omega
theorem ell_eq {u v : V} (X : G.Walk u v) (hX : IsShortestAugPath M X) :
    2 * ell M + 5 = X.length + 4 ∧ ell M + 2 = (X.length + 3) / 2 := by
  have hodd := (aug_facts X hX.1).2
  have hl : (augLen M).toNat = X.length := by rw [← hX.2]; rfl
  unfold ell; rw [hl]; omega
theorem exists_append_of_mem {a b w : V} (X : G.Walk a b) (hw : w ∈ X.support) :
    ∃ (q : G.Walk a w) (r : G.Walk w b), X = q.append r := by
  classical
  exact ⟨X.takeUntil w hw, X.dropUntil w hw, (X.take_spec hw).symm⟩
theorem lemma_3_12_aux {u v : V} (X : G.Walk u v) (hX : IsShortestAugPath M X) :
    (∀ e ∈ X.edges, vlevelE G M (e.map .orig) ≤ ((2 * ell M + 5 : ℕ) : ℕ∞)) ∧
    (∀ w ∈ X.support, vlevelV G M (.orig w) ≤ ((2 * ell M + 5 : ℕ) : ℕ∞)) ∧
    (∀ w ∈ X.support, distA G M (.orig w) ≤ ((ell M + 2 : ℕ) : ℕ∞)) := by
  obtain ⟨h0, hodd⟩ := aug_facts X hX.1
  obtain ⟨hl1, hl2⟩ := ell_eq X hX
  obtain ⟨⟨hpath, -⟩, -, hu, hv⟩ := hX.1
  have hvert : ∀ w ∈ X.support, vlevelV G M (.orig w) ≤ ((X.length + 4 : ℕ) : ℕ∞) := by
    intro w hw
    obtain ⟨q, r, rfl⟩ := exists_append_of_mem X hw
    rw [altOff_append] at h0
    have hq : AP (liftW hu q) := AP_liftW hu q hpath.of_append_left h0.1
    have hr' : AltOff M.edgeSet 0 r.reverse := by
      rw [altOff_reverse]; refine (altOff_congr r ?_).1 h0.2
      rw [Walk.length_append] at hodd; omega
    have hr : AP (liftW hv r.reverse) := AP_liftW hv r.reverse hpath.of_append_right.reverse hr'
    have d1 := dist_le _ hq rfl
    have d2 := dist_le _ hr rfl
    rw [length_liftW] at d1 d2
    rw [Walk.length_reverse] at d2
    have hne : parityOf (q.length + 2) ≠ parityOf (r.length + 2) := by
      rw [Ne, parityOf_eq_iff]; rw [Walk.length_append] at hodd; omega
    rw [vlevelV_eq, Walk.length_append]
    have key : ∀ θ θ' : Parity, θ ≠ θ' →
        dist G M θ (.orig w) + dist G M θ' (.orig w) = dist G M .odd (.orig w) + dist G M .even (.orig w) := by
      intro θ θ' h; cases θ <;> cases θ' <;> first | exact absurd rfl h | rfl | exact add_comm _ _
    rw [← key _ _ hne]
    calc dist G M (parityOf (q.length + 2)) (.orig w) + dist G M (parityOf (r.length + 2)) (.orig w)
        ≤ ((q.length + 2 : ℕ) : ℕ∞) + ((r.length + 2 : ℕ) : ℕ∞) := add_le_add d1 d2
      _ = ((q.length + r.length + 4 : ℕ) : ℕ∞) := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [Walk.edges, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    obtain ⟨p1, p2, hX'⟩ := exists_decomp_of_dart X d hd
    have hde : d.edge = s(d.fst, d.snd) := rfl
    rw [hde, Sym2.map_mk]
    rw [hX'] at h0 hpath hodd
    rw [altOff_append, altOff_cons] at h0
    obtain ⟨hp1, hrho, hp2⟩ := h0
    have hq : AP (liftW hu p1) := AP_liftW hu p1 hpath.of_append_left hp1
    have hlen : X.length = p1.length + 1 + p2.length := by
      rw [hX', Walk.length_append, Walk.length_cons]; ring
    have hr' : AltOff M.edgeSet 0 p2.reverse := by
      rw [altOff_reverse]; refine (altOff_congr p2 ?_).1 hp2
      rw [Walk.length_append, Walk.length_cons] at hodd; omega
    have hr : AP (liftW hv p2.reverse) :=
      AP_liftW hv p2.reverse hpath.of_append_right.of_cons.reverse hr'
    have hρ1 : rho G M s(ExtV.orig d.fst, ExtV.orig d.snd) = parityOf (liftW hu p1).length := by
      rw [rho_eq_parityOf_iff, orig_mem_extMatching_iff, length_liftW]
      rw [zero_add] at hrho; rw [hrho]; omega
    have hρ2 : rho G M s(ExtV.orig d.fst, ExtV.orig d.snd) = parityOf (liftW hv p2.reverse).length := by
      rw [rho_eq_parityOf_iff, orig_mem_extMatching_iff, length_liftW, Walk.length_reverse]
      rw [zero_add] at hrho; rw [hrho]
      rw [Walk.length_append, Walk.length_cons] at hodd; omega
    have d1 := dist_le _ hq hρ1.symm
    have d2 := dist_le _ hr hρ2.symm
    rw [length_liftW] at d1 d2
    rw [Walk.length_reverse] at d2
    rw [vlevelE_mk, hl1, hlen]
    calc dist G M _ (ExtV.orig d.fst) + dist G M _ (ExtV.orig d.snd) + 1
        ≤ ((p1.length + 2 : ℕ) : ℕ∞) + ((p2.length + 2 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((p1.length + 1 + p2.length + 4 : ℕ) : ℕ∞) := by push_cast; ring
  · intro w hw; rw [hl1]; exact hvert w hw
  · intro w hw
    have hb := hvert w hw
    rw [vlevelV] at hb
    have hfin : ((X.length + 4 : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top _
    have hA : distA G M (.orig w) < ⊤ :=
      lt_of_le_of_lt (le_self_add.trans hb) hfin
    have hlt := distA_lt_distB hA
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hA.ne
    obtain ⟨b, hb'⟩ := ENat.ne_top_iff_exists.1 (lt_of_le_of_lt (le_add_self.trans hb) hfin).ne
    rw [← ha, ← hb'] at hb hlt
    have h1 : a + b ≤ X.length + 4 := by exact_mod_cast hb
    have h2 : a < b := by exact_mod_cast hlt
    rw [← ha, hl2]
    exact_mod_cast (by omega : a ≤ (X.length + 3) / 2)
end ForgetAlt.IKYA
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    {u v : V} (X : G.Walk u v) (hX : IsShortestAugPath M X) :
    (∀ e ∈ X.edges, vlevelE G M (e.map .orig) ≤ ((2 * ell M + 5 : ℕ) : ℕ∞)) ∧
    (∀ w ∈ X.support, vlevelV G M (.orig w) ≤ ((2 * ell M + 5 : ℕ) : ℕ∞)) ∧
    (∀ w ∈ X.support, distA G M (.orig w) ≤ ((ell M + 2 : ℕ) : ℕ∞)) :=
  ForgetAlt.IKYA.lemma_3_12_aux X hX
