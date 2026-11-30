-- Prove2me | solution 1 for ForgetAlt.lemma_3_9_math
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:36:18.104357+00:00
-- url     : https://prove2.me/submissions/29452e37-68ad-4e4b-ac68-d9f2f182039b

import Mathlib
import Definitions.hex_18.hex_98.Def_ForgetAlt_PathConstruction
import Theorems.hex_77.hex_cf.Thm_ForgetAlt_lemma_3_3
import Theorems.hex_d5.hex_88.Thm_ForgetAlt_lemma_3_6
namespace ForgetAlt.IKYB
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
end ForgetAlt.IKYB
namespace ForgetAlt.IKYB
open BergeMatching.Core SimpleGraph
section walks
variable {W : Type} {H : SimpleGraph W}
theorem dropUntil_cons_ne [DecidableEq W] {x y z s : W} (hxy : H.Adj x y) (q : H.Walk y z)
    (h : s ∈ (Walk.cons hxy q).support) (hq : s ∈ q.support) (hne : x ≠ s) :
    (Walk.cons hxy q).dropUntil s h = q.dropUntil s hq := by
  simp [Walk.dropUntil, hne]
theorem support_dropUntil_append_left [DecidableEq W] {a m b s : W} (q : H.Walk a m)
    (r : H.Walk m b) (hs : s ∈ q.support) (h : s ∈ (q.append r).support) :
    ((q.append r).dropUntil s h).support = (q.dropUntil s hs).support ++ r.support.tail := by
  induction q with
  | nil =>
    rw [Walk.mem_support_nil_iff] at hs; subst hs
    simp only [Walk.nil_append, Walk.dropUntil_first, Walk.support_nil]
    exact (Walk.cons_tail_support r).symm
  | @cons x y z hxy q ih =>
    by_cases hx : x = s
    · subst hx
      simp [Walk.dropUntil_first, Walk.support_append]
    · have hq : s ∈ q.support := by
        rw [Walk.support_cons, List.mem_cons] at hs
        rcases hs with hs | hs
        · exact absurd hs.symm hx
        · exact hs
      have h' : s ∈ (q.append r).support := by
        rw [Walk.support_append]; exact List.mem_append_left _ hq
      simp only [Walk.cons_append]
      rw [dropUntil_cons_ne hxy (q.append r) _ h' hx, dropUntil_cons_ne hxy q hs hq hx]
      exact ih r hq h'
theorem support_dropUntil_end_of_path [DecidableEq W] {a b : W} (p : H.Walk a b) (hp : p.IsPath)
    (h : b ∈ p.support) : (p.dropUntil b h).support = [b] := by
  have := hp.dropUntil h
  rw [Walk.isPath_iff_eq_nil] at this
  rw [this]; rfl
theorem support_dropUntil_append_right [DecidableEq W] {a m b : W} (q : H.Walk a m)
    (r : H.Walk m b) (hp : (q.append r).IsPath) (h : m ∈ (q.append r).support) :
    ((q.append r).dropUntil m h).support = r.support := by
  rw [support_dropUntil_append_left q r q.end_mem_support h,
    support_dropUntil_end_of_path q hp.of_append_left]
  exact Walk.cons_tail_support r
theorem exists_cross (T : Set W) {a b : W} (p : H.Walk a b) (ha : a ∉ T) (hb : b ∈ T) :
    ∃ y z, s(y, z) ∈ p.edges ∧ y ∉ T ∧ z ∈ T := by
  induction p with
  | nil => exact absurd hb ha
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ T
    · exact ⟨x, y, by simp, ha, hy⟩
    · obtain ⟨y', z', h1, h2, h3⟩ := ih hy hb
      exact ⟨y', z', by simp [h1], h2, h3⟩
theorem stay_out (T : Set W) (e0 : Sym2 W) {a b : W} (p : H.Walk a b) (hp : p.IsTrail)
    (ha : a ∉ T) (hb : b ∉ T)
    (hc : ∀ y z, s(y, z) ∈ p.edges → y ∉ T → z ∈ T → s(y, z) = e0) :
    ∀ w ∈ p.support, w ∉ T := by
  classical
  intro w hw hwT
  obtain ⟨y1, z1, h1, h1y, h1z⟩ := exists_cross T (p.takeUntil w hw) ha hwT
  obtain ⟨y2, z2, h2, h2y, h2z⟩ := exists_cross T (p.dropUntil w hw).reverse hb hwT
  rw [Walk.edges_reverse, List.mem_reverse] at h2
  have e1 := hc y1 z1 (Walk.edges_takeUntil_subset_edges p hw h1) h1y h1z
  have e2 := hc y2 z2 (Walk.edges_dropUntil_subset_edges p hw h2) h2y h2z
  have hd := hp.disjoint_edges_takeUntil_dropUntil hw
  rw [e1] at h1; rw [e2] at h2
  exact hd h1 h2
theorem enter_once (T : Set W) {a b c d : W} (p : H.Walk a b) (ha : a ∉ T) (hb : b ∈ T)
    (hc : c ∉ T) (hd : d ∈ T)
    (hcr : ∀ y z, s(y, z) ∈ p.edges → y ∉ T → z ∈ T → s(y, z) = s(c, d)) :
    ∃ (p1 : H.Walk a c) (h : H.Adj c d) (p2 : H.Walk d b),
      p = p1.append (Walk.cons h p2) ∧ ∀ w ∈ p2.support, w ∈ T := by
  rcases ForgetAlt.IKYB.last_entry T p hb with hall | ⟨y, z, p1, h, p2, rfl, hy, hp2⟩
  · exact absurd (hall a p.start_mem_support) ha
  · have hz : z ∈ T := hp2 z p2.start_mem_support
    have he := hcr y z (by simp [Walk.edges_append]) hy hz
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p1, h, p2, rfl, hp2⟩
    · exact absurd hz hc
end walks
section notree
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem parityOf_eq_iff (a b : ℕ) : parityOf a = parityOf b ↔ a % 2 = b % 2 := by
  unfold parityOf; split_ifs <;> simp <;> omega
theorem parT_f (par : ExtV V → ExtV V) : parT par .f = .f := rfl
theorem parT_ne (par : ExtV V → ExtV V) {v : ExtV V} (hv : v ≠ .f) : parT par v = par v := by
  cases v
  · exact absurd rfl hv
  · rfl
  · rfl
theorem iterate_parT_f (par : ExtV V → ExtV V) (k : ℕ) : (parT par)^[k] .f = .f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, parT_f, ih]
theorem reach_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) : Reach G M w :=
  lt_of_le_of_lt (distA_le_of_mem p hp hw) (ENat.natCast_lt_top _)
theorem splitInc_spec {par : ExtV V → ExtV V} {x : ExtV V} {e : Sym2 (ExtV V)}
    (h : IsIncoming G M par x e) :
    e = s((splitInc G M par x e).1, (splitInc G M par x e).2) ∧
      ¬ InSubtree G M par x (splitInc G M par x e).1 ∧
      InSubtree G M par x (splitInc G M par x e).2 := by
  obtain ⟨-, -, y, z, he, hy, hz⟩ := h
  have hex : ∃ yz : ExtV V × ExtV V, e = s(yz.1, yz.2) ∧ ¬ InSubtree G M par x yz.1 ∧
      InSubtree G M par x yz.2 := ⟨(y, z), he, hy, hz⟩
  unfold splitInc
  rw [dif_pos hex]
  exact hex.choose_spec
theorem levelT_lt_iff {par : ExtV V → ExtV V} {a b : ExtV V} (p : (extGraph G M).Walk a b)
    (L : WithTop (ℕ ×ₗ ℕ)) :
    levelT G M par p < L ↔
      (((toLex ((0 : ℕ), (0 : ℕ)) : ℕ ×ₗ ℕ)) : WithTop (ℕ ×ₗ ℕ)) < L ∧
        ∀ e ∈ p.edges, ¬ IsTreeEdge G M par e → level G M e < L := by
  unfold levelT
  generalize p.edges = l
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · rw [ih]; simp [h]
    · rw [max_lt_iff, ih]
      simp only [h, not_false_eq_true, forall_const]
      tauto
theorem vlevelT_lt_iff {par : ExtV V → ExtV V} {a b : ExtV V} (p : (extGraph G M).Walk a b)
    (L : ℕ∞) :
    vlevelT G M par p < L ↔
      0 < L ∧ ∀ e ∈ p.edges, ¬ IsTreeEdge G M par e → vlevelE G M e < L := by
  unfold vlevelT
  generalize p.edges = l
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h
    · rw [ih]; simp [h]
    · rw [max_lt_iff, ih]
      simp only [h, not_false_eq_true, forall_const]
      tauto
theorem one_le_vlevelE (e : Sym2 (ExtV V)) : 1 ≤ vlevelE G M e := by
  induction e using Sym2.ind with
  | _ y z => rw [vlevelE_mk]; exact le_add_self
theorem zero_lt_level (e : Sym2 (ExtV V)) :
    (((toLex ((0 : ℕ), (0 : ℕ)) : ℕ ×ₗ ℕ)) : WithTop (ℕ ×ₗ ℕ)) < level G M e := by
  by_cases h : vlevelE G M e = ⊤
  · rw [level_of_top h]; exact WithTop.coe_lt_top _
  · rw [level_of_ne_top h, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
    left
    have h1 := one_le_vlevelE (G := G) (M := M) e
    rw [← ENat.natCast_toNat h] at h1
    have h2 : 1 ≤ (vlevelE G M e).toNat := by exact_mod_cast h1
    show 0 < (vlevelE G M e).toNat
    omega
end notree
section tree
variable {V : Type} [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
  {par : ExtV V → ExtV V} (hT : IsABT G M par)
include hM hT
theorem par_spec {v : ExtV V} (hv : v ≠ .f) (hr : Reach G M v) :
    ∃ _ : (extGraph G M).Adj (par v) v, rho G M s(par v, v) = (alpha G M v).flip ∧
      dist G M (alpha G M v).flip (par v) + 1 = distA G M v ∧
      distA G M (par v) < distA G M v := by
  have hc := hT v hv hr
  have hadj : (extGraph G M).Adj (par v) v := by
    obtain ⟨q, h, -⟩ := hc; exact h
  have L := lemma_3_3 G M hM v hr
  exact ⟨hadj, ((L.2.1 _ hadj).1 hc).1, ((L.2.1 _ hadj).1 hc).2, L.1 _ hc⟩
theorem reach_par {v : ExtV V} (hv : v ≠ .f) (hr : Reach G M v) : Reach G M (par v) := by
  obtain ⟨_, _, _, h⟩ := par_spec hM hT hv hr
  exact lt_trans h hr
theorem inSub_dist {x : ExtV V} (k : ℕ) : ∀ (w : ExtV V), Reach G M w →
    (parT par)^[k] w = x → x = w ∨ distA G M x < distA G M w := by
  induction k with
  | zero => intro w _ h; left; exact h.symm
  | succ k ih =>
    intro w hw h
    rw [Function.iterate_succ_apply] at h
    by_cases hwf : w = .f
    · subst hwf; rw [parT_f] at h; exact ih _ hw h
    · rw [parT_ne par hwf] at h
      obtain ⟨_, _, _, hlt⟩ := par_spec hM hT hwf hw
      rcases ih _ (reach_par hM hT hwf hw) h with h1 | h1
      · right; rw [h1]; exact hlt
      · right; exact h1.trans hlt
theorem inSub_le {x w : ExtV V} (h : InSubtree G M par x w) :
    x = w ∨ distA G M x < distA G M w := by
  obtain ⟨hw, k, hk⟩ := h; exact inSub_dist hM hT k w hw hk
theorem inSub_refl {w : ExtV V} (hw : Reach G M w) : InSubtree G M par w w := ⟨hw, 0, rfl⟩
theorem inSub_antisymm {x w : ExtV V} (h1 : InSubtree G M par x w)
    (h2 : InSubtree G M par w x) : x = w := by
  rcases inSub_le hM hT h1 with h | h
  · exact h
  rcases inSub_le hM hT h2 with h' | h'
  · exact h'.symm
  · exact absurd (h.trans h') (lt_irrefl _)
theorem inSub_par {x w : ExtV V} (hx : x ≠ .f) (h : InSubtree G M par x w) (hne : w ≠ x) :
    InSubtree G M par x (par w) := by
  obtain ⟨hw, k, hk⟩ := h
  have hwf : w ≠ .f := by
    rintro rfl; rw [iterate_parT_f] at hk; exact hx hk.symm
  cases k with
  | zero => exact absurd hk hne
  | succ k =>
    rw [Function.iterate_succ_apply, parT_ne par hwf] at hk
    exact ⟨reach_par hM hT hwf hw, k, hk⟩
theorem inSub_of_par {x w : ExtV V} (hw : Reach G M w) (hwf : w ≠ .f)
    (h : InSubtree G M par x (par w)) : InSubtree G M par x w := by
  obtain ⟨-, k, hk⟩ := h
  refine ⟨hw, k + 1, ?_⟩
  rw [Function.iterate_succ_apply, parT_ne par hwf]; exact hk
theorem not_inSub_f {x : ExtV V} (hx : x ≠ .f) : ¬ InSubtree G M par x .f := by
  rintro ⟨-, k, hk⟩; rw [iterate_parT_f] at hk; exact hx hk.symm
theorem par_not_inSub {x : ExtV V} (hx : x ≠ .f) (hr : Reach G M x) :
    ¬ InSubtree G M par x (par x) := by
  intro h
  obtain ⟨_, _, _, hlt⟩ := par_spec hM hT hx hr
  rcases inSub_le hM hT h with h1 | h1
  · rw [← h1] at hlt; exact lt_irrefl _ hlt
  · exact lt_irrefl _ (h1.trans hlt)
theorem tree_cross {x : ExtV V} (hx : x ≠ .f) {e : Sym2 (ExtV V)} (he : IsTreeEdge G M par e)
    {a b : ExtV V} (hab : e = s(a, b)) (ha : ¬ InSubtree G M par x a)
    (hb : InSubtree G M par x b) : b = x ∧ a = par x := by
  obtain ⟨v, hvf, hvr, rfl⟩ := he
  rw [Sym2.eq_iff] at hab
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1] at ha; rw [← h2] at hb
    exact absurd (inSub_of_par hM hT hvr hvf hb) ha
  · rw [← h1] at hb ⊢; rw [← h2] at ha ⊢
    by_cases hvx : v = x
    · exact ⟨hvx, by rw [hvx]⟩
    · exact absurd (inSub_par hM hT hx hb hvx) ha
theorem incoming_exists {x : ExtV V} (hB : distB G M x < ⊤) :
    ∃ e, IsIncoming G M par x e := by
  have hxf : x ≠ .f := by
    rintro rfl; rw [distB_f] at hB; exact lt_irrefl _ hB
  have hr : Reach G M x :=
    lt_of_le_of_lt ((distA_le_dist (beta G M x) x).trans (dist_beta x).le) hB
  obtain ⟨P, hP, hpar, -⟩ := dist_attain (G := G) (M := M) (θ := beta G M x) (x := x)
    (by rw [dist_beta]; exact hB)
  rcases last_entry {w | InSubtree G M par x w} P (inSub_refl hM hT hr) with
    hall | ⟨y, z, p1, h, p2, hPeq, hy, hp2⟩
  · exact absurd (hall _ P.start_mem_support) (not_inSub_f hM hT hxf)
  · have hz : InSubtree G M par x z := hp2 z p2.start_mem_support
    refine ⟨s(y, z), h, ?_, y, z, rfl, hy, hz⟩
    intro htree
    obtain ⟨hzx, hyx⟩ := tree_cross hM hT hxf htree rfl hy hz
    subst hzx
    have hp2path : p2.IsPath := by
      have := hP.1
      rw [hPeq] at this
      exact ((Walk.cons_isPath_iff _ _).1 this.of_append_right).1
    rw [Walk.isPath_iff_eq_nil] at hp2path
    subst hp2path
    rw [← Walk.concat_eq_append] at hPeq
    subst hPeq
    rw [AP_concat_iff] at hP
    obtain ⟨_, hrho, _, _⟩ := par_spec hM hT hxf hr
    rw [Walk.length_concat, parityOf_succ] at hpar
    have h3 := hP.2.2
    rw [← hyx] at hrho
    rw [hrho] at h3
    rw [← h3] at hpar
    unfold beta at hpar
    rw [flip_flip] at hpar
    exact parity_ne_flip _ hpar
theorem mie_isMIE {mie : ExtV V → Sym2 (ExtV V)} (hmie : MIEChoice G M par mie) {x : ExtV V}
    (hB : distB G M x < ⊤) : IsMIE G M par x (mie x) :=
  hmie x (incoming_exists hM hT hB)
theorem cross_is_par {x : ExtV V} (hx : x ≠ .f) {e0 : Sym2 (ExtV V)}
    (hmin : ∀ e, IsIncoming G M par x e → level G M e0 ≤ level G M e) {a b : ExtV V}
    (p : (extGraph G M).Walk a b) (hlev : levelT G M par p < level G M e0) :
    ∀ y z, s(y, z) ∈ p.edges → ¬ InSubtree G M par x y → InSubtree G M par x z →
      s(y, z) = s(par x, x) := by
  intro y z he hy hz
  by_cases ht : IsTreeEdge G M par s(y, z)
  · obtain ⟨h1, h2⟩ := tree_cross hM hT hx ht rfl hy hz
    rw [h1, h2]
  · have hinc : IsIncoming G M par x s(y, z) := ⟨p.edges_subset_edgeSet he, ht, y, z, rfl, hy, hz⟩
    have h1 := hmin _ hinc
    have h2 := ((levelT_lt_iff p _).1 hlev).2 _ he ht
    exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl _)
theorem constructB {x : ExtV V} (hx : x ≠ .f) (hrx : Reach G M x) {y z : ExtV V}
    (hyz : (extGraph G M).Adj y z)
    (hy : ¬ InSubtree G M par x y) (hz : InSubtree G M par x z)
    (hmin : ∀ e, IsIncoming G M par x e → level G M s(y, z) ≤ level G M e)
    (Y : (extGraph G M).Walk .f y) (Z : (extGraph G M).Walk .f z) (hY : AP Y) (hZ : AP Z)
    (hYp : parityOf Y.length = rho G M s(y, z)) (hZp : parityOf Z.length = rho G M s(y, z))
    (hlY : levelT G M par Y < level G M s(y, z)) (hlZ : levelT G M par Z < level G M s(y, z)) :
    ∃ (p1 : (extGraph G M).Walk .f (par x)) (h : (extGraph G M).Adj (par x) x)
      (p2 : (extGraph G M).Walk x z),
      Z = p1.append (Walk.cons h p2) ∧ (∀ w ∈ p2.support, InSubtree G M par x w) ∧
      (∀ w ∈ Y.support, ¬ InSubtree G M par x w) ∧
      AP (Y.append (Walk.cons hyz p2.reverse)) ∧
      parityOf (Y.append (Walk.cons hyz p2.reverse)).length = beta G M x ∧
      distA G M x ≤ ((p1.length + 1 : ℕ) : ℕ∞) ∧
      (Y.append (Walk.cons hyz p2.reverse)).length + p1.length + 1 =
        Y.length + Z.length + 1 := by
  have hcrY := cross_is_par hM hT hx hmin Y hlY
  have hcrZ := cross_is_par hM hT hx hmin Z hlZ
  have hYout := stay_out {w | InSubtree G M par x w} s(par x, x) Y hY.1.isTrail
    (not_inSub_f hM hT hx) hy hcrY
  obtain ⟨p1, h, p2, hZeq, hp2⟩ := enter_once {w | InSubtree G M par x w} Z
    (not_inSub_f hM hT hx) hz (par_not_inSub hM hT hx hrx) (inSub_refl hM hT hrx) hcrZ
  refine ⟨p1, h, p2, hZeq, hp2, hYout, ?_⟩
  have hZpath := hZ.1
  rw [hZeq] at hZpath
  have hp2path : p2.IsPath := ((Walk.cons_isPath_iff _ _).1 hZpath.of_append_right).1
  have hZalt := hZ.2
  rw [hZeq, altOff_append, altOff_cons] at hZalt
  have hpreAP : AP (p1.concat h) := by
    have : AP ((p1.concat h).append p2) := by rw [Walk.concat_append, ← hZeq]; exact hZ
    exact AP_append_left this
  have hpre := (AP_concat_iff p1 h).1 hpreAP
  obtain ⟨_, hrho, _, _⟩ := par_spec hM hT hx hrx
  have hZlen : Z.length = p1.length + (p2.length + 1) := by
    rw [hZeq, Walk.length_append, Walk.length_cons]
  have hmod : Y.length % 2 = Z.length % 2 := (parityOf_eq_iff _ _).1 (hYp.trans hZp.symm)
  have hp1par : parityOf p1.length = (alpha G M x).flip := hpre.2.2.symm.trans hrho
  have hPlen : (Y.append (Walk.cons hyz p2.reverse)).length = Y.length + (p2.length + 1) := by
    rw [Walk.length_append, Walk.length_cons, Walk.length_reverse]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
      Walk.support_reverse]
    refine List.Nodup.append hY.1.support_nodup (List.nodup_reverse.2 hp2path.support_nodup) ?_
    intro a ha hb
    exact hYout a ha (hp2 a (List.mem_reverse.1 hb))
  · rw [altOff_append]
    refine ⟨hY.2, ?_⟩
    rw [altOff_cons]
    refine ⟨?_, ?_⟩
    · rw [zero_add]; exact (rho_eq_parityOf_iff _ _).1 hYp.symm
    · rw [altOff_reverse]
      refine (altOff_congr p2 ?_).2 hZalt.2.2
      omega
  · rw [hPlen]
    unfold beta
    rw [← hp1par]
    exact (parityOf_eq_iff _ _).2 (by omega)
  · have := distA_le_length (p1.concat h) hpreAP
    rwa [Walk.length_concat] at this
  · rw [hPlen]; omega
end tree
end ForgetAlt.IKYB
namespace ForgetAlt.IKYB
open BergeMatching.Core SimpleGraph
section pc
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
  {mie : ExtV V → Sym2 (ExtV V)}
theorem pcr_self (s : ExtV V) (θ : Parity) (e : Sym2 (ExtV V)) :
    PCReturns G M par mie s s θ e [s] := by
  refine ⟨1, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [pathConstruction, if_pos rfl]
theorem pcr_alpha {s t : ExtV V} {θ : Parity} {e : Sym2 (ExtV V)} {L : List (ExtV V)}
    (hne : s ≠ t) (hθ : θ = alpha G M t)
    (h : PCReturns G M par mie s (par t) θ.flip (mie (par t)) L) :
    PCReturns G M par mie s t θ e (L ++ [t]) := by
  obtain ⟨f0, hf0⟩ := h
  refine ⟨f0 + 1, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [pathConstruction, if_neg hne, if_pos hθ, hf0 k (by omega)]
  rfl
theorem pcr_beta {s t : ExtV V} {θ : Parity} {e : Sym2 (ExtV V)} {LY LZ : List (ExtV V)}
    (hne : s ≠ t) (hθ : θ ≠ alpha G M t)
    (hY : PCReturns G M par mie s (splitInc G M par t e).1 (rho G M e)
      (mie (splitInc G M par t e).1) LY)
    (hZ : PCReturns G M par mie t (splitInc G M par t e).2 (rho G M e)
      (mie (splitInc G M par t e).2) LZ) :
    PCReturns G M par mie s t θ e (LY ++ LZ.reverse) := by
  obtain ⟨f1, hf1⟩ := hY
  obtain ⟨f2, hf2⟩ := hZ
  refine ⟨max f1 f2 + 1, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [pathConstruction, if_neg hne, if_neg hθ]
  simp only [hf1 k (by omega), hf2 k (by omega)]
theorem r4_self [DecidableEq V] {x : ExtV V} {θ : Parity} {e : Sym2 (ExtV V)}
    (P : (extGraph G M).Walk .f x) (hP : P.IsPath) (s : ExtV V) (hs : s ∈ P.support)
    (hsx : s = x) : PCReturns G M par mie s x θ e (P.dropUntil s hs).support := by
  subst hsx
  rw [support_dropUntil_end_of_path P hP]
  exact pcr_self _ _ _
end pc
section main
variable {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph}
def Good (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V) (mie : ExtV V → Sym2 (ExtV V)) (x : ExtV V) (θ : Parity)
    (P : (extGraph G M).Walk .f x) : Prop :=
  AP P ∧ parityOf P.length = θ ∧ (P.length : ℕ∞) = dist G M θ x ∧
  (θ = alpha G M x → ∀ e' ∈ P.edges, ¬ IsTreeEdge G M par e' →
    vlevelE G M e' < 2 * distA G M x) ∧
  (θ = beta G M x → ∀ e' ∈ P.edges, ¬ IsTreeEdge G M par e' →
    level G M e' ≤ level G M (mie x)) ∧
  (∀ (s : ExtV V) (hs : s ∈ P.support),
    (∀ w ∈ (P.dropUntil s hs).support, InSubtree G M par s w) →
      PCReturns G M par mie s x θ (mie x) (P.dropUntil s hs).support)
variable (hM : M.IsMatching) {par : ExtV V → ExtV V} (hT : IsABT G M par)
  {mie : ExtV V → Sym2 (ExtV V)} (hmie : MIEChoice G M par mie)
include hM hT hmie
theorem R3_of {x : ExtV V} {θ : Parity} (P : (extGraph G M).Walk .f x)
    (hlen : (P.length : ℕ∞) = dist G M θ x)
    (hR1 : θ = alpha G M x → ∀ e' ∈ P.edges, ¬ IsTreeEdge G M par e' →
      vlevelE G M e' < 2 * distA G M x)
    (hR2 : θ = beta G M x → ∀ e' ∈ P.edges, ¬ IsTreeEdge G M par e' →
      level G M e' ≤ level G M (mie x)) :
    ∀ e ∈ (extGraph G M).edgeSet, x ∈ e → ¬ IsTreeEdge G M par e → vlevelE G M e < ⊤ →
      θ = rho G M e →
        levelT G M par P < level G M e ∧
        (e ∉ EplusH G M x → vlevelT G M par P < vlevelE G M e) := by
  intro e he hxe hnt hfin hθ
  obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.1 hxe
  have hadj : (extGraph G M).Adj x x' := he
  have hfinθ : dist G M θ x < ⊤ := by rw [← hlen]; exact ENat.natCast_lt_top _
  have hr : Reach G M x := lt_of_le_of_lt (distA_le_dist θ x) hfinθ
  by_cases ha : θ = alpha G M x
  · have L := lemma_3_3 G M hM x hr
    have hP3 := (L.2.2 x' hadj.symm).1
    rw [Sym2.eq_swap, ← hθ, ha] at hP3
    have hv : 2 * distA G M x ≤ vlevelE G M s(x, x') := by
      rw [vlevelE_mk, ← hθ, ha, dist_alpha, two_mul, add_assoc]
      exact add_le_add le_rfl hP3
    have hlt : ∀ e' ∈ P.edges, ¬ IsTreeEdge G M par e' → vlevelE G M e' < vlevelE G M s(x, x') :=
      fun e' h1 h2 => lt_of_lt_of_le (hR1 ha e' h1 h2) hv
    refine ⟨(levelT_lt_iff P _).2 ⟨zero_lt_level _, fun e' h1 h2 =>
      level_lt_of_vlevelE_lt (hlt e' h1 h2)⟩, fun _ => (vlevelT_lt_iff P _).2 ⟨?_, hlt⟩⟩
    exact lt_of_lt_of_le zero_lt_one (one_le_vlevelE _)
  · have hb : θ = beta G M x := parity_eq_or _ _ (Ne.symm ha)
    have hB : distB G M x < ⊤ := by rw [← dist_beta, ← hb]; exact hfinθ
    have M6 := (lemma_3_6 G M hM par hT mie hmie x hB).2.2.1 _ he hxe hnt
    have h1 : level G M (mie x) < level G M s(x, x') := by
      apply M6.1
      rintro ⟨-, h⟩
      rw [← hθ, hb] at h
      exact parity_ne_flip _ h.symm
    refine ⟨(levelT_lt_iff P _).2 ⟨zero_lt_level _, fun e' h2 h3 =>
      lt_of_le_of_lt (hR2 hb e' h2 h3) h1⟩, fun hE => (vlevelT_lt_iff P _).2 ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le zero_lt_one (one_le_vlevelE _)
    · intro e' h2 h3
      exact lt_of_le_of_lt (vlevelE_le_of_level_le (hR2 hb e' h2 h3)) (M6.2 hE (hθ.symm.trans hb))
theorem good_nil : Good G M par mie .f .even (Walk.nil : (extGraph G M).Walk .f .f) := by
  refine ⟨AP_nil, rfl, by rw [dist_even_f]; rfl, fun _ e he => by simp at he,
    fun _ e he => by simp at he, ?_⟩
  intro s hs _
  exact r4_self _ Walk.IsPath.nil s hs (by simpa using hs)
theorem good_alpha {x : ExtV V} {θ : Parity} (hx : x ≠ .f) (hfin : dist G M θ x < ⊤)
    (hθ : θ = alpha G M x)
    (ih : ∀ x' θ', dist G M θ' x' < dist G M θ x → ∃ P, Good G M par mie x' θ' P) :
    ∃ P, Good G M par mie x θ P := by
  have hr : Reach G M x := lt_of_le_of_lt (distA_le_dist θ x) hfin
  obtain ⟨hadj, hrho, hd, hlt⟩ := par_spec hM hT hx hr
  have hdθ : dist G M θ x = distA G M x := by rw [hθ, dist_alpha]
  have hd' : dist G M θ.flip (par x) + 1 = dist G M θ x := by rw [hdθ, hθ]; exact hd
  have hfin' : dist G M θ.flip (par x) ≠ ⊤ := by
    intro h; rw [h, top_add] at hd'; rw [← hd'] at hfin; exact lt_irrefl _ hfin
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin'
  obtain ⟨Q, hQAP, hQpar, hQlen, hQR1, hQR2, hQR4⟩ := ih (par x) θ.flip
    (by rw [← hd', ← hn]; exact_mod_cast Nat.lt_succ_self n)
  have hQn : Q.length = n := by rw [← hn] at hQlen; exact_mod_cast hQlen
  have hdistA : distA G M x = ((n + 1 : ℕ) : ℕ∞) := by
    rw [← hdθ, ← hd', ← hn]; norm_cast
  have hxQ : x ∉ Q.support := by
    intro hm
    have := distA_le_of_mem Q hQAP hm
    rw [hdistA, hQn] at this
    norm_cast at this; omega
  have hPAP : AP (Q.concat hadj) :=
    (AP_concat_iff Q hadj).2 ⟨hQAP, hxQ, by rw [hQpar, hrho, hθ]⟩
  refine ⟨Q.concat hadj, hPAP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walk.length_concat, parityOf_succ, hQpar, flip_flip]
  · rw [Walk.length_concat, hdθ, hdistA, hQn]
  · intro _ e' he' hnt
    simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he'
    rcases he' with he' | rfl
    · by_cases hpa : θ.flip = alpha G M (par x)
      · exact lt_of_lt_of_le (hQR1 hpa e' he' hnt) (mul_le_mul_of_nonneg_left hlt.le zero_le)
      · have hpb : θ.flip = beta G M (par x) := parity_eq_or _ _ (Ne.symm hpa)
        have hBn : distB G M (par x) = n := by rw [← dist_beta, ← hpb, ← hn]
        have hBp : distB G M (par x) < ⊤ := by rw [hBn]; exact ENat.natCast_lt_top _
        have M6 := lemma_3_6 G M hM par hT mie hmie (par x) hBp
        have h1 := vlevelE_le_of_level_le (hQR2 hpb e' he' hnt)
        have h3 := distA_lt_distB (reach_par hM hT hx hr)
        rw [hBn] at h3
        obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h3)
        have hV : vlevelV G M (par x) = ((a + n : ℕ) : ℕ∞) := by
          unfold vlevelV; rw [hBn, ← ha]; norm_cast
        rw [← ha] at h3
        norm_cast at h3
        calc vlevelE G M e' ≤ vlevelE G M (mie (par x)) := h1
          _ ≤ vlevelV G M (par x) := M6.2.1
          _ = ((a + n : ℕ) : ℕ∞) := hV
          _ < 2 * distA G M x := by
            rw [hdistA]; norm_cast; omega
    · exact absurd ⟨x, hx, hr, Sym2.eq_swap⟩ hnt
  · intro hb; exact absurd (hθ.symm.trans hb) (parity_ne_flip _)
  · intro s hs hsub
    by_cases hsx : s = x
    · exact r4_self _ hPAP.1 s hs hsx
    · have hsQ : s ∈ Q.support := by
        have hs' := hs
        simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hs'
        exact hs'.resolve_right hsx
      have heq : ((Q.concat hadj).dropUntil s hs).support = (Q.dropUntil s hsQ).support ++ [x] :=
        support_dropUntil_append_left Q (Walk.cons hadj Walk.nil) hsQ hs
      rw [heq] at hsub ⊢
      exact pcr_alpha hsx hθ (hQR4 s hsQ (fun w hw => hsub w (List.mem_append_left _ hw)))
theorem good_beta {x : ExtV V} {θ : Parity} (hx : x ≠ .f) (hfin : dist G M θ x < ⊤)
    (hθ : θ ≠ alpha G M x)
    (ih : ∀ x' θ', dist G M θ' x' < dist G M θ x → ∃ P, Good G M par mie x' θ' P) :
    ∃ P, Good G M par mie x θ P := by
  have hb : θ = beta G M x := parity_eq_or _ _ (Ne.symm hθ)
  have hB : distB G M x < ⊤ := by rw [← dist_beta, ← hb]; exact hfin
  have hr : Reach G M x := lt_of_le_of_lt (distA_le_dist θ x) hfin
  have hMIE := mie_isMIE hM hT hmie hB
  obtain ⟨heq, hy, hz⟩ := splitInc_spec hMIE.1
  set y := (splitInc G M par x (mie x)).1 with hydef
  set z := (splitInc G M par x (mie x)).2 with hzdef
  have M6 := lemma_3_6 G M hM par hT mie hmie x hB
  have hvol := M6.2.1
  have hh := M6.2.2.2.2
  rw [heq] at hvol hh
  rw [hlevelE_mk] at hh
  have hdy : dist G M (rho G M s(y, z)) y < dist G M θ x := by
    rw [hb, dist_beta]; exact lt_of_le_of_lt (le_max_left _ _) hh
  have hdz : dist G M (rho G M s(y, z)) z < dist G M θ x := by
    rw [hb, dist_beta]; exact lt_of_le_of_lt (le_max_right _ _) hh
  obtain ⟨Y, hYAP, hYpar, hYlen, hYR1, hYR2, hYR4⟩ := ih y _ hdy
  obtain ⟨Z, hZAP, hZpar, hZlen, hZR1, hZR2, hZR4⟩ := ih z _ hdz
  have hadj : (extGraph G M).Adj y z := by
    have := hMIE.1.1; rw [heq] at this; exact this
  have hnt : ¬ IsTreeEdge G M par s(y, z) := by
    have := hMIE.1.2.1; rwa [heq] at this
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hr.ne
  obtain ⟨b, hb'⟩ := ENat.ne_top_iff_exists.1 hB.ne
  have hVfin : vlevelV G M x < ⊤ := by
    unfold vlevelV; rw [← ha, ← hb']; exact ENat.natCast_lt_top _ |>.trans_le' (by norm_cast)
  have hfinE : vlevelE G M s(y, z) < ⊤ := lt_of_le_of_lt hvol hVfin
  have hlY := (R3_of hM hT hmie Y hYlen hYR1 hYR2 s(y, z) hadj (Sym2.mem_mk_left y z) hnt
    hfinE rfl).1
  have hlZ := (R3_of hM hT hmie Z hZlen hZR1 hZR2 s(y, z) hadj (Sym2.mem_mk_right y z) hnt
    hfinE rfl).1
  have hmin : ∀ e, IsIncoming G M par x e → level G M s(y, z) ≤ level G M e := by
    rw [← heq]; exact hMIE.2
  obtain ⟨p1, h, p2, hZeq, hp2, hYout, hPAP, hPpar, hdA, hPlen⟩ :=
    constructB hM hT hx hr hadj hy hz hmin Y Z hYAP hZAP hYpar hZpar hlY hlZ
  refine ⟨Y.append (Walk.cons hadj p2.reverse), hPAP, hPpar.trans hb.symm, ?_, ?_, ?_, ?_⟩
  · have hlow := dist_le _ hPAP (hPpar.trans hb.symm)
    have hθb : dist G M θ x = (b : ℕ∞) := by rw [hb, dist_beta, hb']
    rw [hθb] at hlow ⊢
    rw [vlevelE_mk, ← hYlen, ← hZlen] at hvol
    unfold vlevelV at hvol
    rw [← ha, ← hb'] at hvol
    rw [← ha] at hdA
    norm_cast at hvol hdA hlow ⊢
    omega
  · intro h'; exact absurd h' hθ
  · intro _ e' he' hnt'
    rw [heq]
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons, Walk.edges_reverse,
      List.mem_reverse] at he'
    rcases he' with h1 | rfl | h1
    · exact le_of_lt (((levelT_lt_iff Y _).1 hlY).2 e' h1 hnt')
    · exact le_rfl
    · have h2 : e' ∈ Z.edges := by
        rw [hZeq, Walk.edges_append, Walk.edges_cons]; simp [h1]
      exact le_of_lt (((levelT_lt_iff Z _).1 hlZ).2 e' h2 hnt')
  · intro s hs hsub
    by_cases hsx : s = x
    · exact r4_self _ hPAP.1 s hs hsx
    · have hxs : InSubtree G M par s x := hsub x (Walk.end_mem_support _)
      have hsY : s ∈ Y.support := by
        have hs' := hs
        rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
          Walk.support_reverse, List.mem_reverse] at hs'
        rcases hs' with h1 | h1
        · exact h1
        · exact absurd (inSub_antisymm hM hT hxs (hp2 s h1)) hsx
      have heqS : ((Y.append (Walk.cons hadj p2.reverse)).dropUntil s hs).support =
          (Y.dropUntil s hsY).support ++ p2.support.reverse := by
        rw [support_dropUntil_append_left Y _ hsY hs, Walk.support_cons, List.tail_cons,
          Walk.support_reverse]
      rw [heqS] at hsub ⊢
      have hYR4' := hYR4 s hsY (fun w hw => hsub w (List.mem_append_left _ hw))
      have hZeq' : Z = (p1.concat h).append p2 := by rw [hZeq, Walk.concat_append]
      subst hZeq'
      have hxZ : x ∈ ((p1.concat h).append p2).support := by
        rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support _)
      have heqZ := support_dropUntil_append_right (p1.concat h) p2 hZAP.1 hxZ
      have hZR4' := hZR4 x hxZ (by rw [heqZ]; exact hp2)
      rw [heqZ] at hZR4'
      have hrho : rho G M (mie x) = rho G M s(y, z) := by rw [heq]
      refine pcr_beta hsx hθ ?_ ?_
      · rw [hrho]; exact hYR4'
      · rw [hrho]; exact hZR4'
theorem exists_good (n : ℕ) : ∀ x θ, dist G M θ x = n → ∃ P, Good G M par mie x θ P := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro x θ hn
  have ih : ∀ x' θ', dist G M θ' x' < dist G M θ x → ∃ P, Good G M par mie x' θ' P := by
    intro x' θ' hlt
    rw [hn] at hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hm] at hlt
    exact ihn m (by exact_mod_cast hlt) x' θ' hm.symm
  have hfin : dist G M θ x < ⊤ := by rw [hn]; exact ENat.natCast_lt_top _
  by_cases hxf : x = .f
  · subst hxf
    cases θ
    · rw [dist_odd_f] at hfin; exact absurd hfin (lt_irrefl _)
    · exact ⟨Walk.nil, good_nil hM hT hmie⟩
  by_cases hθ : θ = alpha G M x
  · exact good_alpha hM hT hmie hxf hfin hθ ih
  · exact good_beta hM hT hmie hxf hfin hθ ih
theorem exists_good' {x : ExtV V} {θ : Parity} (h : dist G M θ x < ⊤) :
    ∃ P, Good G M par mie x θ P := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  exact exists_good hM hT hmie n x θ hn.symm
end main
end ForgetAlt.IKYB
namespace ForgetAlt.IKYB
open BergeMatching.Core SimpleGraph
section aug
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
def liftW : ∀ {a b : V}, G.Walk a b → (extGraph G M).Walk (.orig a) (.orig b)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (show (extGraph G M).Adj (.orig _) (.orig _) from h) (liftW p)
theorem orig_injective : Function.Injective (ExtV.orig : V → ExtV V) :=
  fun _ _ h => ExtV.orig.inj h
theorem liftW_support {a b : V} (g : G.Walk a b) :
    (liftW (M := M) g).support = g.support.map ExtV.orig := by
  induction g with
  | nil => rfl
  | cons h p ih => simp [liftW, ih]
theorem liftW_length {a b : V} (g : G.Walk a b) : (liftW (M := M) g).length = g.length := by
  induction g with
  | nil => rfl
  | cons h p ih => simp [liftW, ih]
theorem liftW_edges {a b : V} (g : G.Walk a b) :
    (liftW (M := M) g).edges = g.edges.map (Sym2.map ExtV.orig) := by
  induction g with
  | nil => rfl
  | cons h p ih => simp [liftW, ih]
theorem liftW_isPath {a b : V} (g : G.Walk a b) : (liftW (M := M) g).IsPath ↔ g.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def, liftW_support, List.nodup_map_iff orig_injective]
theorem orig_mem_EM {a b : V} :
    s(ExtV.orig a, ExtV.orig b) ∈ extMatching G M ↔ s(a, b) ∈ M.edgeSet := by
  rw [Subgraph.mem_edgeSet]
  constructor
  · rintro (⟨a', b', h, he⟩ | ⟨u, -, he⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; cases h2; exact h
      · cases h1; cases h2; exact h.symm
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> cases h1
  · intro h; exact Or.inl ⟨a, b, h, rfl⟩
theorem map_mem_EM (e : Sym2 V) : e.map ExtV.orig ∈ extMatching G M ↔ e ∈ M.edgeSet := by
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.map_pair_eq]; exact orig_mem_EM
theorem altOff_map {a b : V} (g : G.Walk a b) (c : ℕ) :
    AltOff (extMatching G M) c (liftW (M := M) g) ↔ AltOff M.edgeSet c g := by
  induction g generalizing c with
  | nil => exact Iff.rfl
  | cons h g ih =>
    show AltOff (extMatching G M) c (Walk.cons _ (liftW g)) ↔ _
    rw [altOff_cons, altOff_cons, ih, orig_mem_EM]
theorem all_orig {x y : ExtV V} (q : (extGraph G M).Walk x y) : q.IsPath →
    (∃ a, x = .orig a) → (∃ b, y = .orig b) → ExtV.f ∉ q.support →
    ∀ v ∈ q.support, ∃ c, v = .orig c := by
  induction q with
  | nil =>
    intro _ ha _ _ v hv
    rw [Walk.mem_support_nil_iff] at hv; subst hv; exact ha
  | @cons x w y h q ih =>
    intro hp ha hb hf v hv
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨a, rfl⟩ := ha
    rw [Walk.support_cons, List.mem_cons] at hv hf
    have hf' : ExtV.f ∉ q.support := fun h' => hf (Or.inr h')
    cases w with
    | f => exact absurd q.start_mem_support hf'
    | orig c =>
      rcases hv with rfl | hv
      · exact ⟨a, rfl⟩
      · exact ih hp.1 ⟨c, rfl⟩ hb hf' v hv
    | aux c =>
      exfalso
      have hca : c = a ∧ IsNeutral M c := h
      cases q with
      | nil => obtain ⟨b, hb⟩ := hb; cases hb
      | @cons _ w2 _ h2 q2 =>
        cases w2 with
        | f => exact hf' (by simp)
        | aux d => exact h2
        | orig d =>
          have hcd : c = d ∧ IsNeutral M c := h2
          obtain ⟨rfl, -⟩ := hca
          obtain ⟨rfl, -⟩ := hcd
          exact hp.2 (by simp)
theorem lift_aux {x y : ExtV V} (q : (extGraph G M).Walk x y) :
    (∀ v ∈ q.support, ∃ c, v = .orig c) → ∀ (a b : V) (hx : x = .orig a) (hy : y = .orig b),
      ∃ g : G.Walk a b, liftW (M := M) g = q.copy hx hy := by
  induction q with
  | nil =>
    intro _ a b hx hy
    subst hx
    cases hy
    exact ⟨Walk.nil, rfl⟩
  | @cons x w y h q ih =>
    intro hall a b hx hy
    obtain ⟨c, rfl⟩ := hall w (by simp)
    subst hx; subst hy
    obtain ⟨g, hg⟩ := ih (fun v hv => hall v (by simp [hv])) c b rfl rfl
    have h' : G.Adj a c := h
    refine ⟨Walk.cons h' g, ?_⟩
    rw [Walk.copy_rfl_rfl] at hg
    rw [Walk.copy_rfl_rfl]
    show Walk.cons _ (liftW g) = _
    rw [hg]
theorem lift {a b : V} (q : (extGraph G M).Walk (.orig a) (.orig b))
    (hall : ∀ v ∈ q.support, ∃ c, v = .orig c) : ∃ g : G.Walk a b, liftW (M := M) g = q := by
  obtain ⟨g, hg⟩ := lift_aux q hall a b rfl rfl
  exact ⟨g, by rwa [Walk.copy_rfl_rfl] at hg⟩
theorem decompose {u : V} (p : (extGraph G M).Walk .f (.orig u)) (hp : p.IsPath) :
    ∃ (w : V) (q : (extGraph G M).Walk .f (.orig w)) (g : G.Walk w u), IsNeutral M w ∧
      p = q.append (liftW (M := M) g) ∧ q.length = 2 ∧
      q.support = [.f, .aux w, .orig w] ∧ q.edges = [s(.f, .aux w), s(.aux w, .orig w)] := by
  cases p with
  | @cons _ v1 _ h1 p1 =>
    cases v1 with
    | f => cases h1
    | orig c => cases h1
    | aux w =>
      cases p1 with
      | @cons _ v2 _ h2 p2 =>
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff] at hp
        cases v2 with
        | f => exact absurd (by simp) hp.2
        | aux d => cases h2
        | orig c =>
          have hwc : w = c ∧ IsNeutral M w := h2
          obtain ⟨rfl, hw⟩ := hwc
          have hf : ExtV.f ∉ p2.support := fun h' => hp.2 (by simp [h'])
          obtain ⟨g, hg⟩ := lift p2 (all_orig p2 hp.1.1 ⟨w, rfl⟩ ⟨u, rfl⟩ hf)
          refine ⟨w, Walk.cons h1 (Walk.cons h2 Walk.nil), g, hw, ?_, rfl, rfl, rfl⟩
          rw [hg]; rfl
def stub {w : V} (hw : IsNeutral M w) : (extGraph G M).Walk .f (.orig w) :=
  Walk.cons (show (extGraph G M).Adj .f (.aux w) from hw)
    (Walk.cons (show (extGraph G M).Adj (.aux w) (.orig w) from ⟨rfl, hw⟩) Walk.nil)
theorem stub_length {w : V} (hw : IsNeutral M w) : (stub hw).length = 2 := rfl
theorem AP_build {a u : V} (ha : IsNeutral M a) (g : G.Walk a u) (hg : g.IsPath)
    (halt : AltOff M.edgeSet 0 g) : AP ((stub ha).append (liftW (M := M) g)) := by
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp only [stub, Walk.cons_append, Walk.nil_append, Walk.support_cons, liftW_support]
    refine List.nodup_cons.2 ⟨by simp, List.nodup_cons.2 ⟨by simp, ?_⟩⟩
    exact hg.support_nodup.map orig_injective
  · rw [altOff_append]
    refine ⟨⟨by simp [f_edge_not_mem], ⟨by simp; exact Or.inr ⟨a, ha, rfl⟩, trivial⟩⟩, ?_⟩
    rw [stub_length, altOff_map]
    exact (altOff_congr g (by norm_num)).1 halt
theorem AP_decomp {w u : V} (q : (extGraph G M).Walk .f (.orig w)) (g : G.Walk w u)
    (hq : q.length = 2) (h : AP (q.append (liftW (M := M) g))) :
    g.IsPath ∧ AltOff M.edgeSet 0 g := by
  refine ⟨(liftW_isPath g).1 h.1.of_append_right, ?_⟩
  have := ((altOff_append q _ 0).1 h.2).2
  rw [hq, altOff_map] at this
  exact (altOff_congr g (by norm_num)).1 this
theorem aug_head {a b : V} (g : G.Walk a b) (ha : IsNeutral M a) :
    ∀ e ∈ g.edges.head?, e ∉ M.edgeSet := by
  intro e he
  cases g with
  | nil => simp at he
  | cons h g' =>
    simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he
    exact fun hm => ha _ hm (Sym2.mem_mk_left _ _)
theorem aug_alt {a b : V} {g : G.Walk a b} (hg : IsAugPath M g) : AltOff M.edgeSet 0 g :=
  ((isAlternatingWrt_iff_of_head g (aug_head g hg.2.2.1)).1 hg.1.2).2
theorem aug_odd {a b : V} {g : G.Walk a b} (hg : IsAugPath M g) : g.length % 2 = 1 := by
  have h0 := aug_alt hg
  have h1 : AltOff M.edgeSet (g.length + 1) g.reverse := by
    rw [altOff_reverse]; exact (altOff_congr g (by omega)).1 h0
  have hb := hg.2.2.2
  have hab := hg.2.1
  generalize g.reverse = r at h1
  cases r with
  | nil => exact absurd rfl hab
  | @cons _ v _ h r' =>
    have := h1.1
    have hnm : s(b, v) ∉ M.edgeSet := fun hm => hb _ hm (Sym2.mem_mk_left _ _)
    rw [this] at hnm
    omega
theorem aug_reverse {a b : V} {g : G.Walk a b} (hg : IsAugPath M g) : IsAugPath M g.reverse := by
  refine ⟨⟨hg.1.1.reverse, hg.1.1.isTrail.reverse, ?_⟩, hg.2.1.symm, hg.2.2.2, hg.2.2.1⟩
  rw [Walk.edges_reverse, List.isChain_reverse]
  exact hg.1.2.2.imp (fun e e' h => by tauto)
theorem two_le_length {c : V} (p : (extGraph G M).Walk .f (.orig c)) (hp : p.IsPath) :
    2 ≤ p.length := by
  obtain ⟨w, q, g, -, rfl, hq, -⟩ := decompose p hp
  rw [Walk.length_append, hq]; omega
theorem two_le_dist (θ : Parity) (c : V) : 2 ≤ dist G M θ (.orig c) := by
  rw [dist_def']
  refine le_iInf₂ fun p hp => ?_
  exact_mod_cast two_le_length p hp.1.1
theorem dist_even_orig {u : V} (hu : IsNeutral M u) : dist G M .even (.orig u) = 2 := by
  apply le_antisymm _ (two_le_dist _ _)
  have h := dist_le (θ := .even) ((stub hu).append (liftW (M := M) (Walk.nil : G.Walk u u)))
    (AP_build hu Walk.nil Walk.IsPath.nil trivial)
    (by rw [Walk.length_append, stub_length, liftW_length, Walk.length_nil]; rfl)
  exact h
noncomputable def Aend (M : G.Subgraph) (u : V) : ℕ∞ :=
  ⨅ (p : Σ a, G.Walk a u) (_ : IsAugPath M p.2), (p.2.length : ℕ∞)
theorem dist_odd_orig {u : V} (hu : IsNeutral M u) : dist G M .odd (.orig u) = Aend M u + 2 := by
  apply le_antisymm
  · by_cases hA : Aend M u = ⊤
    · rw [hA, top_add]; exact le_top
    · obtain ⟨⟨a, g⟩, hg, hgl⟩ := iInf_attain (P := fun p : (Σ a, G.Walk a u) => IsAugPath M p.2)
        (fun p => p.2.length) (lt_top_iff_ne_top.2 hA)
      have hP := AP_build hg.2.2.1 g hg.1.1 (aug_alt hg)
      have hpar : parityOf ((stub hg.2.2.1).append (liftW (M := M) g)).length = .odd := by
        rw [Walk.length_append, stub_length, liftW_length, parityOf_eq_odd_iff]
        have h' : g.length % 2 = 1 := aug_odd hg
        omega
      have := dist_le _ hP hpar
      rw [Walk.length_append, stub_length, liftW_length] at this
      refine this.trans (le_of_eq ?_)
      unfold Aend; rw [← hgl]; push_cast; ring
  · rw [dist_def']
    refine le_iInf₂ fun p ⟨hp, hpar⟩ => ?_
    obtain ⟨w, q, g, hw, rfl, hq, -⟩ := decompose p hp.1
    obtain ⟨hgp, hga⟩ := AP_decomp q g hq hp
    have hwu : w ≠ u := by
      rintro rfl
      have := Walk.isPath_iff_eq_nil.1 hgp
      subst this
      rw [Walk.length_append, hq, liftW_length, Walk.length_nil] at hpar
      simp [parityOf] at hpar
    have hAug : IsAugPath M g := ⟨⟨hgp, hgp.isTrail, chain_of_altOff g 0 hga⟩, hwu, hw, hu⟩
    have : Aend M u ≤ g.length := iInf₂_le (⟨w, g⟩ : Σ a, G.Walk a u) hAug
    rw [Walk.length_append, hq, liftW_length]
    calc Aend M u + 2 ≤ (g.length : ℕ∞) + 2 := add_le_add this le_rfl
      _ = ((2 + g.length : ℕ) : ℕ∞) := by push_cast; ring
theorem augLen_spec (hA : HasAugPath M) : ∃ n : ℕ, augLen M = n ∧ n % 2 = 1 ∧
    (∃ (a b : V) (p : G.Walk a b), IsAugPath M p ∧ p.length = n) ∧
    ∀ (a b : V) (p : G.Walk a b), IsAugPath M p → n ≤ p.length := by
  classical
  have hex : ∃ n, ∃ (a b : V) (p : G.Walk a b), IsAugPath M p ∧ p.length = n := by
    obtain ⟨a, b, p, hp⟩ := hA; exact ⟨_, a, b, p, hp, rfl⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex,
    fun a b p hp => Nat.find_min' hex ⟨a, b, p, hp, rfl⟩⟩
  · apply le_antisymm
    · obtain ⟨a, b, p, hp, hl⟩ := Nat.find_spec hex
      rw [← hl]; unfold augLen
      exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le p (iInf_le _ hp)))
    · unfold augLen
      refine le_iInf fun a => le_iInf fun b => le_iInf fun p => le_iInf fun hp => ?_
      exact_mod_cast Nat.find_min' hex ⟨a, b, p, hp, rfl⟩
  · obtain ⟨a, b, p, hp, hl⟩ := Nat.find_spec hex; rw [← hl]; exact aug_odd hp
theorem part2 (hA : HasAugPath M) (u : V) (hu : IsNeutral M u) :
    ((2 * ell M + 5 : ℕ) : ℕ∞) ≤ vlevelV G M (.orig u) ∧
      (vlevelV G M (.orig u) = ((2 * ell M + 5 : ℕ) : ℕ∞) ↔
        ∃ (a b : V) (p : G.Walk a b), IsShortestAugPath M p ∧ (a = u ∨ b = u)) := by
  obtain ⟨n, hn, hodd, -, hmin⟩ := augLen_spec hA
  have hell : 2 * ell M + 5 = n + 4 := by
    unfold ell; rw [hn, ENat.toNat_coe]; omega
  rw [vlevelV_eq, dist_odd_orig hu, dist_even_orig hu, hell]
  have hAge : (n : ℕ∞) ≤ Aend M u :=
    le_iInf₂ fun p hp => by exact_mod_cast hmin _ _ p.2 hp
  refine ⟨?_, ⟨fun heq => ?_, ?_⟩⟩
  · calc ((n + 4 : ℕ) : ℕ∞) = (n : ℕ∞) + 2 + 2 := by push_cast; ring
      _ ≤ Aend M u + 2 + 2 := by gcongr
  · have hAfin : Aend M u ≠ ⊤ := by
      intro h; rw [h] at heq
      rw [top_add, top_add] at heq
      exact ENat.top_ne_coe _ heq
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hAfin
    rw [← hm] at heq
    have hmn : m = n := by
      have : ((m + 2 + 2 : ℕ) : ℕ∞) = ((n + 4 : ℕ) : ℕ∞) := by push_cast; exact heq
      norm_cast at this; omega
    obtain ⟨⟨a, g⟩, hg, hgl⟩ := iInf_attain (P := fun p : (Σ a, G.Walk a u) => IsAugPath M p.2)
      (fun p => p.2.length) (lt_top_iff_ne_top.2 hAfin)
    refine ⟨a, u, g, ⟨hg, ?_⟩, Or.inr rfl⟩
    rw [hn]
    have : (g.length : ℕ∞) = Aend M u := hgl
    rw [this, ← hm, hmn]
  · rintro ⟨a, b, p, ⟨hp, hplen⟩, hab⟩
    rw [hn] at hplen
    have hle : Aend M u ≤ n := by
      rcases hab with rfl | rfl
      · have := iInf₂_le (f := fun (q : Σ c, G.Walk c a) (_ : IsAugPath M q.2) => (q.2.length : ℕ∞))
          (⟨b, p.reverse⟩ : Σ c, G.Walk c a) (aug_reverse hp)
        simp only [Walk.length_reverse] at this
        rw [← hplen]; exact this
      · have := iInf₂_le (f := fun (q : Σ a, G.Walk a b) (_ : IsAugPath M q.2) => (q.2.length : ℕ∞))
          (⟨a, p⟩ : Σ c, G.Walk c b) hp
        rw [← hplen]; exact this
    rw [le_antisymm hle hAge]; push_cast; ring
end aug
end ForgetAlt.IKYB
namespace ForgetAlt.IKYB
open BergeMatching.Core SimpleGraph
section mie
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem exists_MIE {par : ExtV V → ExtV V} {t : ExtV V} (h : ∃ e, IsIncoming G M par t e) :
    ∃ e, IsMIE G M par t e := by
  obtain ⟨L, ⟨e0, he0, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
    {L | ∃ e, IsIncoming G M par t e ∧ level G M e = L}
    (by obtain ⟨e, he⟩ := h; exact ⟨_, e, he, rfl⟩)
  exact ⟨e0, he0, fun e' he' => not_lt.1 (hmin _ ⟨e', he', rfl⟩)⟩
noncomputable def mieOf (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V)
    (t : ExtV V) : Sym2 (ExtV V) :=
  open Classical in if h : ∃ e, IsMIE G M par t e then h.choose else s(.f, .f)
theorem mieOf_choice (par : ExtV V → ExtV V) : MIEChoice G M par (mieOf G M par) := by
  intro t h
  unfold mieOf
  rw [dif_pos (exists_MIE h)]
  exact (exists_MIE h).choose_spec
end mie
section l38
variable {V : Type} [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
  {par : ExtV V → ExtV V} (hT : IsABT G M par)
include hM hT
theorem reach_to_f (n : ℕ) : ∀ w, Reach G M w → (distA G M w).toNat = n →
    InSubtree G M par .f w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  by_cases hwf : w = .f
  · subst hwf; exact inSub_refl hM hT hw
  · obtain ⟨_, _, _, hlt⟩ := par_spec hM hT hwf hw
    have hrp := reach_par hM hT hwf hw
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hw.ne
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hrp.ne
    rw [← ha, ← hb] at hlt
    rw [← ha, ENat.toNat_coe] at hn
    norm_cast at hlt
    have := ih b (by omega) (par w) hrp (by rw [← hb, ENat.toNat_coe])
    exact inSub_of_par hM hT hw hwf this
theorem reach_inSub_f {w : ExtV V} (hw : Reach G M w) : InSubtree G M par .f w :=
  reach_to_f hM hT _ w hw rfl
variable [DecidableEq V]
theorem beta_path {mie : ExtV V → Sym2 (ExtV V)} (hmie : MIEChoice G M par mie) {x : ExtV V}
    (hx : x ≠ .f) (hrx : Reach G M x) {e0 : Sym2 (ExtV V)} (hinc : IsIncoming G M par x e0)
    (hmin : ∀ e, IsIncoming G M par x e → level G M e0 ≤ level G M e)
    (hfin : vlevelE G M e0 < ⊤) :
    ∃ P : (extGraph G M).Walk .f x, AP P ∧ parityOf P.length = beta G M x ∧
      (P.length : ℕ∞) + distA G M x ≤ vlevelE G M e0 := by
  obtain ⟨heq, hy, hz⟩ := splitInc_spec hinc
  set y := (splitInc G M par x e0).1
  set z := (splitInc G M par x e0).2
  have hadj : (extGraph G M).Adj y z := by
    have := hinc.1; rw [heq] at this; exact this
  have hnt : ¬ IsTreeEdge G M par s(y, z) := by
    have := hinc.2.1; rwa [heq] at this
  rw [heq] at hfin hmin ⊢
  have hfin' := hfin
  rw [vlevelE_mk] at hfin'
  have hdy : dist G M (rho G M s(y, z)) y < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans le_self_add) hfin'
  have hdz : dist G M (rho G M s(y, z)) z < ⊤ :=
    lt_of_le_of_lt (le_add_self.trans le_self_add) hfin'
  obtain ⟨Y, hYAP, hYpar, hYlen, hYR1, hYR2, -⟩ := exists_good' hM hT hmie hdy
  obtain ⟨Z, hZAP, hZpar, hZlen, hZR1, hZR2, -⟩ := exists_good' hM hT hmie hdz
  have hlY := (R3_of hM hT hmie Y hYlen hYR1 hYR2 s(y, z) hadj (Sym2.mem_mk_left y z) hnt
    hfin rfl).1
  have hlZ := (R3_of hM hT hmie Z hZlen hZR1 hZR2 s(y, z) hadj (Sym2.mem_mk_right y z) hnt
    hfin rfl).1
  obtain ⟨p1, h, p2, -, -, -, hPAP, hPpar, hdA, hPlen⟩ :=
    constructB hM hT hx hrx hadj hy hz hmin Y Z hYAP hZAP hYpar hZpar hlY hlZ
  refine ⟨_, hPAP, hPpar, ?_⟩
  rw [vlevelE_mk, ← hYlen, ← hZlen]
  calc _ ≤ ((Y.append (Walk.cons hadj p2.reverse)).length : ℕ∞) + ((p1.length + 1 : ℕ) : ℕ∞) :=
        add_le_add le_rfl hdA
    _ = (((Y.append (Walk.cons hadj p2.reverse)).length + p1.length + 1 : ℕ) : ℕ∞) := by
        push_cast; ring
    _ = (Y.length : ℕ∞) + Z.length + 1 := by rw [hPlen]; push_cast; ring
theorem part1 {v : ExtV V} (hv : Reach G M v) :
    vlevelV G M v = ⨅ (e : Sym2 (ExtV V)) (_ : IsIncoming G M par v e), vlevelE G M e := by
  have hmie := mieOf_choice (G := G) (M := M) par
  by_cases hvf : v = .f
  · subst hvf
    rw [vlevelV, distB_f, add_top]
    symm
    refine le_antisymm le_top (le_iInf₂ fun e he => ?_)
    obtain ⟨-, -, a, b, rfl, ha, -⟩ := he
    have hna : ¬ Reach G M a := fun h => ha (reach_inSub_f hM hT h)
    have hda : distA G M a = ⊤ := not_lt_top_iff.1 hna
    have hda' : dist G M (rho G M s(a, b)) a = ⊤ := top_unique (hda ▸ distA_le_dist _ a)
    rw [vlevelE_mk, hda', top_add, top_add]
  · by_cases hB : distB G M v < ⊤
    · have hMIE := mie_isMIE hM hT hmie hB
      have hvol := (lemma_3_6 G M hM par hT (mieOf G M par) hmie v hB).2.1
      have hVfin : vlevelV G M v < ⊤ := by
        unfold vlevelV
        exact WithTop.add_lt_top.2 ⟨hv, hB⟩
      obtain ⟨P, hPAP, hPpar, hPle⟩ :=
        beta_path hM hT hmie hvf hv hMIE.1 hMIE.2 (lt_of_le_of_lt hvol hVfin)
      have hlow : distB G M v ≤ P.length := by rw [← dist_beta]; exact dist_le P hPAP hPpar
      have heqv : vlevelE G M (mieOf G M par v) = vlevelV G M v := by
        refine le_antisymm hvol ?_
        unfold vlevelV
        rw [add_comm]
        exact (add_le_add hlow le_rfl).trans hPle
      apply le_antisymm
      · exact le_iInf₂ fun e he => heqv ▸ vlevelE_le_of_level_le (hMIE.2 e he)
      · exact (iInf₂_le (mieOf G M par v) hMIE.1).trans heqv.le
    · have hBt : distB G M v = ⊤ := not_lt_top_iff.1 hB
      rw [vlevelV, hBt, add_top]
      symm
      refine le_antisymm le_top (le_iInf₂ fun e he => ?_)
      by_contra hlt0
      have hlt := not_le.1 hlt0
      have hMIE := hmie v ⟨e, he⟩
      have hfin : vlevelE G M (mieOf G M par v) < ⊤ :=
        lt_of_le_of_lt (vlevelE_le_of_level_le (hMIE.2 e he)) hlt
      obtain ⟨P, hPAP, hPpar, -⟩ := beta_path hM hT hmie hvf hv hMIE.1 hMIE.2 hfin
      have := dist_le P hPAP hPpar
      rw [dist_beta, hBt] at this
      exact (not_le.2 (ENat.natCast_lt_top _)) this
end l38
end ForgetAlt.IKYB
namespace ForgetAlt.IKYB
open BergeMatching.Core SimpleGraph
section misc
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem support_getLast? {a b : V} (g : G.Walk a b) : g.support.getLast? = some b := by
  induction g with
  | nil => rfl
  | cons h g ih =>
    rw [Walk.support_cons, List.getLast?_cons, ih]
    rfl
theorem walk_prop {S : V → Prop} {a b : V} (g : G.Walk a b)
    (hstep : ∀ c d, s(c, d) ∈ g.edges → S d → S c) (hb : S b) : ∀ v ∈ g.support, S v := by
  induction g with
  | nil => intro v hv; rw [Walk.mem_support_nil_iff] at hv; subst hv; exact hb
  | @cons x y z h g ih =>
    have ih' := ih (fun c d hcd => hstep c d (by simp [hcd])) hb
    intro v hv
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hstep v y (by simp) (ih' y g.start_mem_support)
    · exact ih' v hv
theorem AP_aux {w : V} (hw : IsNeutral M w) :
    AP (Walk.cons (show (extGraph G M).Adj .f (.aux w) from hw) Walk.nil) := by
  refine ⟨?_, ⟨by simp [f_edge_not_mem], trivial⟩⟩
  rw [Walk.isPath_def]; simp
theorem reach_aux {w : V} (hw : IsNeutral M w) : Reach G M (.aux w) ∧ distA G M (.aux w) ≤ 1 := by
  have := distA_le_length _ (AP_aux (G := G) (M := M) hw)
  exact ⟨lt_of_le_of_lt this (ENat.natCast_lt_top _), this⟩
theorem reach_orig {w : V} (hw : IsNeutral M w) : Reach G M (.orig w) := by
  have := distA_le_length _ (AP_build hw (Walk.nil : G.Walk w w) Walk.IsPath.nil trivial)
  exact lt_of_le_of_lt this (ENat.natCast_lt_top _)
theorem alpha_orig {w : V} (hw : IsNeutral M w) : alpha G M (.orig w) = .even := by
  unfold alpha
  rw [if_neg (not_lt.2 (by rw [dist_even_orig hw]; exact two_le_dist _ _))]
theorem distA_orig {w : V} (hw : IsNeutral M w) : distA G M (.orig w) = 2 := by
  rw [← dist_alpha, alpha_orig hw, dist_even_orig hw]
end misc
section l39
variable {V : Type} [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
  {par : ExtV V → ExtV V} (hT : IsABT G M par)
include hM hT
theorem par_aux {w : V} (hw : IsNeutral M w) : par (.aux w) = .f := by
  obtain ⟨hadj, -, hd, -⟩ := par_spec hM hT (by simp) (reach_aux hw).1
  have h1 := (reach_aux (G := G) (M := M) hw).2
  generalize par (.aux w) = q at hadj hd
  cases q with
  | f => rfl
  | orig c =>
    exfalso
    have h2 := two_le_dist (G := G) (M := M) (alpha G M (.aux w)).flip c
    have : (2 : ℕ∞) + 1 ≤ 1 := (add_le_add h2 le_rfl).trans (hd.symm ▸ h1)
    norm_num at this
  | aux c => cases hadj
theorem par_orig {w : V} (hw : IsNeutral M w) : par (.orig w) = .aux w := by
  obtain ⟨hadj, -, hd, -⟩ := par_spec hM hT (by simp) (reach_orig hw)
  rw [distA_orig hw] at hd
  generalize par (.orig w) = q at hadj hd
  cases q with
  | f => cases hadj
  | orig c =>
    exfalso
    have h2 := two_le_dist (G := G) (M := M) (alpha G M (.orig w)).flip c
    have : (2 : ℕ∞) + 1 ≤ 2 := (add_le_add h2 le_rfl).trans hd.le
    norm_num at this
  | aux c =>
    have : c = w ∧ IsNeutral M c := hadj
    rw [this.1]
theorem anc_orig {w : V} (hw : IsNeutral M w) {x : ExtV V} (h : InSubtree G M par x (.orig w)) :
    x = .orig w ∨ x = .aux w ∨ x = .f := by
  obtain ⟨-, k, hk⟩ := h
  rcases k with _ | _ | k
  · left; exact hk.symm
  · right; left
    rw [Function.iterate_one, parT_ne par (by simp), par_orig hM hT hw] at hk; exact hk.symm
  · right; right
    have h1 : parT par (.orig w) = .aux w := by rw [parT_ne par (by simp), par_orig hM hT hw]
    have h2 : parT par (.aux w) = .f := by rw [parT_ne par (by simp), par_aux hM hT hw]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, h2, iterate_parT_f] at hk
    exact hk.symm
theorem root_eq {w r : V} (hw : IsNeutral M w) (h : InSubtree G M par (.orig r) (.orig w)) :
    r = w := by
  rcases anc_orig hM hT hw h with h1 | h1 | h1 <;> cases h1; rfl
theorem roots_disjoint {u t : V} (hu : IsNeutral M u) (ht : IsNeutral M t) (hut : u ≠ t)
    {x : ExtV V} (h1 : InSubtree G M par (.orig u) x) (h2 : InSubtree G M par (.orig t) x) :
    False := by
  obtain ⟨hx, k, hk⟩ := h1
  obtain ⟨-, k', hk'⟩ := h2
  rcases le_total k k' with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, Function.iterate_add_apply, hk] at hk'
    exact hut (root_eq hM hT hu ⟨reach_orig hu, m, hk'⟩).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, Function.iterate_add_apply, hk'] at hk
    exact hut (root_eq hM hT ht ⟨reach_orig ht, m, hk⟩)
theorem crit_not_tree {e : Sym2 (ExtV V)} (hc : IsCritical G M e) : ¬ IsTreeEdge G M par e := by
  rintro ⟨v, hv, hr, rfl⟩
  exact hc.2 ⟨v, par v, ⟨hr, hT v hv hr⟩, rfl⟩
theorem crit_not_Eplus {e : Sym2 (ExtV V)} (hc : IsCritical G M e) (x : ExtV V) :
    e ∉ EplusH G M x := by
  rintro ⟨u', hu', rfl⟩
  exact hc.2 ⟨x, u', hu', rfl⟩
variable [DecidableEq V]
theorem stays_in_root (hA : HasAugPath M) {u : V} (hu : IsNeutral M u) {x : ExtV V}
    (P : (extGraph G M).Walk .f x)
    (hlev : vlevelT G M par P < ((2 * ell M + 5 : ℕ) : ℕ∞)) :
    ∀ c d, s(ExtV.orig c, ExtV.orig d) ∈ P.edges → InSubtree G M par (.orig u) (.orig d) →
      InSubtree G M par (.orig u) (.orig c) := by
  intro c d he hd
  by_contra hc
  have htree : ¬ IsTreeEdge G M par s(ExtV.orig c, ExtV.orig d) := by
    intro ht
    obtain ⟨-, h2⟩ := tree_cross hM hT (by simp) ht rfl hc hd
    rw [par_orig hM hT hu] at h2
    cases h2
  have hinc : IsIncoming G M par (.orig u) s(ExtV.orig c, ExtV.orig d) :=
    ⟨P.edges_subset_edgeSet he, htree, _, _, rfl, hc, hd⟩
  have h1 : vlevelV G M (.orig u) ≤ vlevelE G M s(ExtV.orig c, ExtV.orig d) := by
    rw [part1 hM hT (reach_orig hu)]; exact iInf₂_le _ hinc
  have h2 := (part2 hA u hu).1
  have h3 := ((vlevelT_lt_iff P _).1 hlev).2 _ he htree
  exact absurd (lt_of_lt_of_le h3 (h2.trans h1)) (lt_irrefl _)
theorem root_part (hA : HasAugPath M) {u y : V} (hu : IsNeutral M u)
    (hyu : InSubtree G M par (.orig u) (.orig y)) (Y : (extGraph G M).Walk .f (.orig y))
    (hY : AP Y) (hlev : vlevelT G M par Y < ((2 * ell M + 5 : ℕ) : ℕ∞)) :
    ∃ (q : (extGraph G M).Walk .f (.orig u)) (g : G.Walk u y),
      Y = q.append (liftW (M := M) g) ∧ q.length = 2 ∧ g.IsPath ∧ AltOff M.edgeSet 0 g ∧
      ∀ v ∈ g.support, InSubtree G M par (.orig u) (.orig v) := by
  obtain ⟨w, q, g, hw, rfl, hq, -⟩ := decompose Y hY.1
  obtain ⟨hgp, hga⟩ := AP_decomp q g hq hY
  have hall : ∀ v ∈ g.support, InSubtree G M par (.orig u) (.orig v) := by
    refine walk_prop (S := fun v => InSubtree G M par (.orig u) (.orig v)) g ?_ hyu
    intro c d hcd hd
    refine stays_in_root hM hT hA hu _ hlev c d ?_ hd
    rw [Walk.edges_append, liftW_edges]
    exact List.mem_append_right _ (List.mem_map.2 ⟨s(c, d), hcd, rfl⟩)
  have hwu : u = w := root_eq hM hT hw (hall w g.start_mem_support)
  subst hwu
  exact ⟨q, g, rfl, hq, hgp, hga, hall⟩
variable {mie : ExtV V → Sym2 (ExtV V)} (hmie : MIEChoice G M par mie)
include hmie
theorem main39 (hA : HasAugPath M) (y z u t : V)
    (hcrit : IsCritical G M s(.orig y, .orig z))
    (hvol : vlevelE G M s(.orig y, .orig z) = ((2 * ell M + 5 : ℕ) : ℕ∞))
    (hu : IsNeutral M u) (ht : IsNeutral M t) (hut : u ≠ t)
    (hyu : InSubtree G M par (.orig u) (.orig y)) (hzt : InSubtree G M par (.orig t) (.orig z)) :
    ∃ (X : G.Walk u t) (X₁ X₂ : List V),
      PCReturns G M par mie (.orig u) (.orig t) .odd s(.orig y, .orig z) (X.support.map .orig) ∧
      IsShortestAugPath M X ∧ X.support = X₁ ++ X₂ ∧ X₁.getLast? = some y ∧
      X₂.head? = some z ∧ (∀ w ∈ X₁, InSubtree G M par (.orig u) (.orig w)) ∧
      (∀ w ∈ X₂, InSubtree G M par (.orig t) (.orig w)) ∧
      (∀ e ∈ X.edges, e ≠ s(y, z) → ¬ IsTreeEdge G M par (e.map .orig) →
        vlevelE G M (e.map .orig) < ((2 * ell M + 5 : ℕ) : ℕ∞)) := by
  set e : Sym2 (ExtV V) := s(.orig y, .orig z) with he
  have hadjE : (extGraph G M).Adj (.orig y) (.orig z) := hcrit.1
  have hadj : G.Adj y z := hadjE
  have hnt := crit_not_tree hM hT hcrit
  have hfin : vlevelE G M e < ⊤ := by rw [hvol]; exact ENat.natCast_lt_top _
  have hfin' := hfin
  rw [he, vlevelE_mk] at hfin'
  have hdy : dist G M (rho G M e) (.orig y) < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans le_self_add) hfin'
  have hdz : dist G M (rho G M e) (.orig z) < ⊤ :=
    lt_of_le_of_lt (le_add_self.trans le_self_add) hfin'
  obtain ⟨Y, hYAP, hYpar, hYlen, hYR1, hYR2, hYR4⟩ := exists_good' hM hT hmie hdy
  obtain ⟨Z, hZAP, hZpar, hZlen, hZR1, hZR2, hZR4⟩ := exists_good' hM hT hmie hdz
  have hlY := (R3_of hM hT hmie Y hYlen hYR1 hYR2 e hadjE (Sym2.mem_mk_left _ _) hnt hfin
    rfl).2 (crit_not_Eplus hM hT hcrit _)
  have hlZ := (R3_of hM hT hmie Z hZlen hZR1 hZR2 e hadjE (Sym2.mem_mk_right _ _) hnt hfin
    rfl).2 (crit_not_Eplus hM hT hcrit _)
  rw [hvol] at hlY hlZ
  obtain ⟨qY, gY, rfl, hqY, hgYp, hgYa, hgYin⟩ := root_part hM hT hA hu hyu _ hYAP hlY
  obtain ⟨qZ, gZ, rfl, hqZ, hgZp, hgZa, hgZin⟩ := root_part hM hT hA ht hzt _ hZAP hlZ
  have hYl : (qY.append (liftW (M := M) gY)).length = gY.length + 2 := by
    rw [Walk.length_append, hqY, liftW_length]; omega
  have hZl : (qZ.append (liftW (M := M) gZ)).length = gZ.length + 2 := by
    rw [Walk.length_append, hqZ, liftW_length]; omega
  have hmod : gY.length % 2 = gZ.length % 2 := by
    have := (parityOf_eq_iff _ _).1 (hYpar.trans hZpar.symm)
    rw [hYl, hZl] at this; omega
  obtain ⟨n, hn, hodd, -, -⟩ := augLen_spec hA
  have hell : 2 * ell M + 5 = n + 4 := by
    unfold ell; rw [hn, ENat.toNat_coe]; omega
  have hsum : gY.length + gZ.length + 1 = n := by
    have h1 := hvol
    rw [he, vlevelE_mk, ← hYlen, ← hZlen, hYl, hZl, hell] at h1
    norm_cast at h1; omega
  set X : G.Walk u t := gY.append (Walk.cons hadj gZ.reverse) with hX
  have hXsupp : X.support = gY.support ++ gZ.support.reverse := by
    rw [hX, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
  have hXlen : X.length = gY.length + 1 + gZ.length := by
    rw [hX, Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega
  have hXalt : AltOff M.edgeSet 0 X := by
    rw [hX, altOff_append]
    refine ⟨hgYa, ?_⟩
    rw [altOff_cons]
    refine ⟨?_, ?_⟩
    · rw [← orig_mem_EM (G := G), zero_add]
      have := (rho_eq_parityOf_iff (G := G) (M := M) e _).1 hYpar.symm
      rw [hYl] at this
      rw [this]; omega
    · rw [altOff_reverse]
      exact (altOff_congr gZ (by omega)).1 hgZa
  have hXpath : X.IsPath := by
    rw [Walk.isPath_def, hXsupp]
    refine List.Nodup.append hgYp.support_nodup (List.nodup_reverse.2 hgZp.support_nodup) ?_
    intro a ha hb
    exact roots_disjoint hM hT hu ht hut (hgYin a ha) (hgZin a (List.mem_reverse.1 hb))
  have hXaug : IsAugPath M X := ⟨⟨hXpath, hXpath.isTrail, chain_of_altOff X 0 hXalt⟩, hut, hu, ht⟩
  have hdisj : ¬ InSubtree G M par (.orig t) (.orig y) :=
    fun h => roots_disjoint hM hT hu ht hut hyu h
  have hinc : IsIncoming G M par (.orig t) e := ⟨hadjE, hnt, _, _, rfl, hdisj, hzt⟩
  obtain ⟨hsp, hsp1, hsp2⟩ := splitInc_spec hinc
  have hsplit : splitInc G M par (.orig t) e = (.orig y, .orig z) := by
    rw [he, Sym2.eq_iff] at hsp
    rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1.symm h2.symm
    · exact absurd (h2 ▸ hzt) hsp1
  have hmemY : (ExtV.orig u) ∈ (qY.append (liftW (M := M) gY)).support := by
    rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support _)
  have hdY := support_dropUntil_append_right qY (liftW (M := M) gY) hYAP.1 hmemY
  have hRY := hYR4 _ hmemY (by
    rw [hdY, liftW_support]; intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw; exact hgYin v hv)
  rw [hdY, liftW_support] at hRY
  have hmemZ : (ExtV.orig t) ∈ (qZ.append (liftW (M := M) gZ)).support := by
    rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support _)
  have hdZ := support_dropUntil_append_right qZ (liftW (M := M) gZ) hZAP.1 hmemZ
  have hRZ := hZR4 _ hmemZ (by
    rw [hdZ, liftW_support]; intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw; exact hgZin v hv)
  rw [hdZ, liftW_support] at hRZ
  have hPC : PCReturns G M par mie (.orig u) (.orig t) .odd e (X.support.map .orig) := by
    have hne : (ExtV.orig u : ExtV V) ≠ .orig t := fun h => hut (ExtV.orig.inj h)
    have hθ : Parity.odd ≠ alpha G M (.orig t) := by rw [alpha_orig ht]; simp
    have := pcr_beta (G := G) (M := M) (par := par) (mie := mie) (θ := .odd) (e := e) hne hθ
      (by rw [hsplit]; exact hRY) (by rw [hsplit]; exact hRZ)
    rw [hXsupp, List.map_append, List.map_reverse]
    exact this
  refine ⟨X, gY.support, gZ.support.reverse, hPC, ⟨hXaug, ?_⟩, hXsupp, support_getLast? gY,
    ?_, hgYin, fun w hw => hgZin w (List.mem_reverse.1 hw), ?_⟩
  · rw [hXlen, hn]; norm_cast; omega
  · rw [List.head?_reverse]; exact support_getLast? gZ
  · intro e' he' hne' hnt'
    rw [hX, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons,
      Walk.edges_reverse, List.mem_reverse] at he'
    rcases he' with h1 | h1 | h1
    · refine ((vlevelT_lt_iff _ _).1 hlY).2 _ ?_ hnt'
      rw [Walk.edges_append, liftW_edges]
      exact List.mem_append_right _ (List.mem_map.2 ⟨e', h1, rfl⟩)
    · exact absurd h1 hne'
    · refine ((vlevelT_lt_iff _ _).1 hlZ).2 _ ?_ hnt'
      rw [Walk.edges_append, liftW_edges]
      exact List.mem_append_right _ (List.mem_map.2 ⟨e', h1, rfl⟩)
end l39
end ForgetAlt.IKYB
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsMatching) (hA : HasAugPath M) (par : ExtV V → ExtV V) (hT : IsABT G M par)
    (mie : ExtV V → Sym2 (ExtV V)) (hmie : MIEChoice G M par mie) (y z u t : V)
    (hcrit : IsCritical G M s(.orig y, .orig z))
    (hvol : vlevelE G M s(.orig y, .orig z) = ((2 * ell M + 5 : ℕ) : ℕ∞))
    (hu : IsNeutral M u) (ht : IsNeutral M t) (hut : u ≠ t)
    (hyu : InSubtree G M par (.orig u) (.orig y)) (hzt : InSubtree G M par (.orig t) (.orig z)) :
    ∃ (X : G.Walk u t) (X₁ X₂ : List V),
      PCReturns G M par mie (.orig u) (.orig t) .odd s(.orig y, .orig z) (X.support.map .orig) ∧
      IsShortestAugPath M X ∧ X.support = X₁ ++ X₂ ∧ X₁.getLast? = some y ∧
      X₂.head? = some z ∧ (∀ w ∈ X₁, InSubtree G M par (.orig u) (.orig w)) ∧
      (∀ w ∈ X₂, InSubtree G M par (.orig t) (.orig w)) ∧
      (∀ e ∈ X.edges, e ≠ s(y, z) → ¬ IsTreeEdge G M par (e.map .orig) →
        vlevelE G M (e.map .orig) < ((2 * ell M + 5 : ℕ) : ℕ∞)) := by
  classical
  exact ForgetAlt.IKYB.main39 hM hT hmie hA y z u t hcrit hvol hu ht hut hyu hzt
