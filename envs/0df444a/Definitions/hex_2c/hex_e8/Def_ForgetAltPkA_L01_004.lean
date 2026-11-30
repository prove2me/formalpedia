-- Prove2me | Definitions.hex_2c.hex_e8.Def_ForgetAltPkA_L01_004
-- name    : ForgetAltPkA_L01_004
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:03.40037+00:00
-- url     : https://prove2.me/theorems/2ce85a97-2ead-585d-b10e-b7dbfae90386
-- title:
--   Forgetting Alternation packaged proof, part 01_004
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L01_004` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_d9.hex_47.Def_ForgetAlt_ABT
import Mathlib
import Theorems.hex_d5.hex_88.Thm_ForgetAlt_lemma_3_6
import Theorems.hex_5a.hex_1e.Thm_ForgetAlt_lemma_3_8
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.ACD
open ForgetAlt
variable {V : Type}
noncomputable instance instFintypeExtV [Fintype V] : Fintype (ExtV V) :=
  Fintype.ofEquiv (Option (V ⊕ V))
    { toFun := fun | none => .f | some (.inl v) => .orig v | some (.inr v) => .aux v
      invFun := fun | .f => none | .orig v => some (.inl v) | .aux v => some (.inr v)
      left_inv := by intro x; rcases x with _ | _ | _ <;> rfl
      right_inv := by intro x; cases x <;> rfl }
inductive Ent (V : Type) where
  | disc (v p : ExtV V) (k : ℕ)
  | edge (y z : ExtV V)
  deriving DecidableEq
structure St (V : Type) where
  A : ExtV V → ℕ∞
  D : Parity → ExtV V → ℕ∞
  par : ExtV V → ExtV V
  top : ExtV V → ExtV V
  Q : Multiset (ℕ × Ent V)
  cur : ℕ
  ins : Set (Sym2 (ExtV V))
  walk : Option (ExtV V × ExtV V × ℕ)
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : G.Subgraph) (mp : ℕ)
def init : St V where
  A := fun _ => ⊤
  D := fun _ _ => ⊤
  par := id
  top := id
  Q := {(0, .disc .f .f 0)}
  cur := 0
  ins := ∅
  walk := none
noncomputable def vol (s : St V) (θ : Parity) (v x : ExtV V) : ℕ :=
  (s.D θ v).toNat + (s.D θ x).toNat + 1
def edgeCond (s : St V) (v : ExtV V) (θ : Parity) (x : ExtV V) : Prop :=
  (extGraph G M).Adj v x ∧ rho G M s(v, x) = θ ∧ s.A x ≠ ⊤ ∧ s.D θ x ≠ ⊤ ∧ s.par v ≠ x ∧
    s.par x ≠ v ∧ s(v, x) ∉ s.ins ∧ vol s θ v x ≤ mp
noncomputable def newEnt (s : St V) (v : ExtV V) (θ : Parity) (x : ExtV V) :
    Multiset (ℕ × Ent V) :=
  open Classical in
  if (extGraph G M).Adj v x ∧ rho G M s(v, x) = θ ∧ s.A x = ⊤ ∧
      2 * ((s.D θ v).toNat + 1) ≤ mp then
    {(max (2 * ((s.D θ v).toNat + 1)) s.cur, .disc x v ((s.D θ v).toNat + 1))}
  else if edgeCond G M mp s v θ x then {(max (vol s θ v x) s.cur, .edge v x)}
  else 0
noncomputable def notify (s : St V) (v : ExtV V) (θ : Parity) : St V :=
  { s with
    Q := s.Q + ∑ x : ExtV V, newEnt G M mp s v θ x
    ins := s.ins ∪ {e | ∃ x, edgeCond G M mp s v θ x ∧ e = s(v, x)} }
def discover (s : St V) (v p : ExtV V) (k : ℕ) : St V :=
  { s with
    A := Function.update s.A v (k : ℕ∞)
    D := fun θ u => if θ = parityOf k ∧ u = v then (k : ℕ∞) else s.D θ u
    par := Function.update s.par v p }
def ord (s : St V) (x y : ExtV V) : ExtV V × ExtV V :=
  open Classical in if s.A x < s.A y then (y, x) else (x, y)
noncomputable def ubeta (s : St V) (x : ExtV V) : Parity := (parityOf (s.A x).toNat).flip
def bad (s : St V) (x : ExtV V) (w : ℕ) : Prop :=
  s.A x = ⊤ ∨ s.D (ubeta s x) x ≠ ⊤ ∨ s.top (s.par x) = x ∨ (w : ℕ∞) < s.A x
noncomputable def contract (s : St V) (x y : ExtV V) (w : ℕ) : St V :=
  { s with
    D := fun θ u => if θ = ubeta s x ∧ u = x then ((w - (s.A x).toNat : ℕ) : ℕ∞) else s.D θ u
    top := fun u => if s.top u = x then s.top (s.par x) else s.top u
    walk := some (s.top (s.par x), y, w) }
inductive Step : St V → St V → Prop
  | advance (s : St V) : s.walk = none → (∀ e, (s.cur, e) ∉ s.Q) → s.cur ≤ mp →
      Step s { s with cur := s.cur + 1 }
  | discNew (s : St V) (v p : ExtV V) (k : ℕ) : s.walk = none → (s.cur, .disc v p k) ∈ s.Q →
      s.A v = ⊤ →
      Step s (notify G M mp (discover { s with Q := s.Q.erase (s.cur, .disc v p k) } v p k) v
        (parityOf k))
  | discOld (s : St V) (v p : ExtV V) (k : ℕ) : s.walk = none → (s.cur, .disc v p k) ∈ s.Q →
      s.A v ≠ ⊤ → Step s { s with Q := s.Q.erase (s.cur, .disc v p k) }
  | edge (s : St V) (y z : ExtV V) : s.walk = none → (s.cur, .edge y z) ∈ s.Q →
      Step s { s with Q := s.Q.erase (s.cur, .edge y z), walk := some (s.top y, s.top z, s.cur) }
  | walkEnd (s : St V) (x : ExtV V) (w : ℕ) : s.walk = some (x, x, w) →
      Step s { s with walk := none }
  | walkAbort (s : St V) (x0 y0 : ExtV V) (w : ℕ) : s.walk = some (x0, y0, w) → x0 ≠ y0 →
      bad s (ord s x0 y0).1 w → Step s { s with walk := none }
  | walkStep (s : St V) (x0 y0 : ExtV V) (w : ℕ) : s.walk = some (x0, y0, w) → x0 ≠ y0 →
      ¬ bad s (ord s x0 y0).1 w →
      Step s (notify G M mp (contract s (ord s x0 y0).1 (ord s x0 y0).2 w) (ord s x0 y0).1
        (ubeta s (ord s x0 y0).1))
def Final (s : St V) : Prop := s.walk = none ∧ mp < s.cur
end ForgetAlt.FA.ACD
namespace ForgetAlt.FA
open ForgetAlt
def S_ACD : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : G.Subgraph), M.IsMatching →
    ∀ mp : ℕ, 2 * Fintype.card (ExtV V) + 2 ≤ mp →
    ∀ s : ACD.St V, Relation.ReflTransGen (ACD.Step G M mp) ACD.init s → ACD.Final mp s →
      (∀ θ v, s.D θ v = dist G M θ v) ∧ IsABT G M s.par
end ForgetAlt.FA
end
section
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
end
section
namespace ForgetAlt.IKYA
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem lt_top_of_add_one_lt {a b : ℕ∞} (h : a + 1 = b) (hb : b < ⊤) : a < ⊤ := by
  rw [← h] at hb
  exact lt_of_le_of_lt le_self_add hb
theorem concat_or_short {u' u : ExtV V} (q : (extGraph G M).Walk .f u') (hq : AP q)
    (h : (extGraph G M).Adj u' u) (hr : rho G M s(u', u) = parityOf q.length) :
    distA G M u < q.length ∨ AP (q.concat h) := by
  by_cases hu : u ∈ q.support
  · left; exact distA_lt_of_mem q hq hu (h.ne).symm
  · right; exact (AP_concat_iff q h).2 ⟨hq, hu, hr⟩
theorem mem_candParents_iff {u u' : ExtV V} :
    u' ∈ candParents G M u ↔ ∃ (q : (extGraph G M).Walk .f u') (h : (extGraph G M).Adj u' u),
      AP (q.concat h) ∧ parityOf (q.length + 1) = alpha G M u ∧
        ((q.length + 1 : ℕ) : ℕ∞) = distA G M u := by
  unfold candParents
  simp only [Set.mem_ofPred_eq, isAltPath_iff_AP, Walk.length_concat]
theorem parityOf_eq_flip_iff (k : ℕ) (θ : Parity) : parityOf (k + 1) = θ ↔ parityOf k = θ.flip := by
  rw [parityOf_succ]; cases parityOf k <;> cases θ <;> simp [Parity.flip]
theorem candParents_dist_lt {u u' : ExtV V} (hu' : u' ∈ candParents G M u) :
    distA G M u' < distA G M u := by
  obtain ⟨q, h, hap, -, hl⟩ := mem_candParents_iff.1 hu'
  rw [← hl]
  have hq : AP q := ((AP_concat_iff q h).1 hap).1
  exact (distA_le_length q hq).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
theorem candParents_iff {u u' : ExtV V} (hu : Reach G M u) (h : (extGraph G M).Adj u' u) :
    u' ∈ candParents G M u ↔
      rho G M s(u', u) = (alpha G M u).flip ∧ dist G M (alpha G M u).flip u' + 1 = distA G M u := by
  constructor
  · intro hc
    obtain ⟨q, h', hap, hpar, hl⟩ := mem_candParents_iff.1 hc
    obtain ⟨hq, -, hr⟩ := (AP_concat_iff q h').1 hap
    have hpq : parityOf q.length = (alpha G M u).flip := (parityOf_eq_flip_iff _ _).1 hpar
    refine ⟨hr.trans hpq, ?_⟩
    have hle := dist_le q hq hpq
    apply le_antisymm
    · rw [← hl]; push_cast; exact add_le_add_left hle 1
    · by_contra hlt
      push Not at hlt
      have hfin : dist G M (alpha G M u).flip u' < ⊤ := by
        refine lt_of_le_of_lt (le_self_add) (lt_of_lt_of_le hlt ?_)
        rw [← hl]; exact le_top
      obtain ⟨q', hq', hpar', hl'⟩ := dist_attain hfin
      rw [← hl'] at hlt
      rcases concat_or_short q' hq' h (by rw [hpar', hr, hpq]) with hs | hs
      · have : distA G M u < (q'.length : ℕ∞) + 1 := lt_of_lt_of_le hs le_self_add
        exact absurd (lt_trans hlt this) (lt_irrefl _)
      · have := distA_le_length _ hs
        rw [Walk.length_concat] at this
        push_cast at this
        exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
  · rintro ⟨hr, hd⟩
    have hfin : dist G M (alpha G M u).flip u' < ⊤ := lt_top_of_add_one_lt hd hu
    obtain ⟨q, hq, hpar, hl⟩ := dist_attain hfin
    rw [← hl] at hd
    rcases concat_or_short q hq h (by rw [hpar, hr]) with hs | hs
    · have : distA G M u < (q.length : ℕ∞) + 1 := lt_of_lt_of_le hs le_self_add
      rw [hd] at this; exact absurd this (lt_irrefl _)
    · refine mem_candParents_iff.2 ⟨q, h, hs, ?_, by push_cast; exact hd⟩
      rw [parityOf_eq_flip_iff, hpar]
theorem distA_le_dist_rho_add_one {u u' : ExtV V} (h : (extGraph G M).Adj u' u) :
    distA G M u ≤ dist G M (rho G M s(u', u)) u' + 1 := by
  by_cases hfin : dist G M (rho G M s(u', u)) u' < ⊤
  · obtain ⟨q, hq, hpar, hl⟩ := dist_attain hfin
    rw [← hl]
    rcases concat_or_short q hq h hpar.symm with hs | hs
    · exact hs.le.trans le_self_add
    · have := distA_le_length _ hs
      rw [Walk.length_concat] at this; push_cast at this; exact this
  · rw [not_lt_top_iff.1 hfin]; simp
theorem distA_lt_dist_rho_add_one {u u' : ExtV V} (hu : Reach G M u)
    (h : (extGraph G M).Adj u' u) (he : s(u', u) ∉ EplusH G M u) :
    distA G M u < dist G M (rho G M s(u', u)) u' + 1 := by
  refine lt_of_le_of_ne (distA_le_dist_rho_add_one h) (fun heq => he ?_)
  have hfin : dist G M (rho G M s(u', u)) u' < ⊤ := lt_top_of_add_one_lt heq.symm hu
  obtain ⟨q, hq, hpar, hl⟩ := dist_attain hfin
  rw [← hl] at heq
  rcases concat_or_short q hq h hpar.symm with hs | hs
  · have : distA G M u < (q.length : ℕ∞) + 1 := lt_of_lt_of_le hs le_self_add
    rw [heq] at this; exact absurd this (lt_irrefl _)
  · have hlen : ((q.concat h).length : ℕ∞) = distA G M u := by
      rw [Walk.length_concat, heq]; push_cast; rfl
    refine ⟨u', ⟨hu, ?_⟩, Sym2.eq_swap⟩
    exact mem_candParents_iff.2 ⟨q, h, hs, by
      rw [← Walk.length_concat q h]; exact parity_eq_alpha _ hs hlen, by
      rw [← hlen, Walk.length_concat]⟩
theorem lemma_3_3_aux (u : ExtV V) (hu : Reach G M u) :
    (∀ u' ∈ candParents G M u, distA G M u' < distA G M u) ∧
    (∀ u', (extGraph G M).Adj u' u →
      (u' ∈ candParents G M u ↔
        rho G M s(u', u) = (alpha G M u).flip ∧ dist G M (alpha G M u).flip u' + 1 = distA G M u)) ∧
    (∀ u', (extGraph G M).Adj u' u →
      distA G M u ≤ dist G M (rho G M s(u', u)) u' + 1 ∧
      (s(u', u) ∉ EplusH G M u → distA G M u < dist G M (rho G M s(u', u)) u' + 1)) :=
  ⟨fun _ hu' => candParents_dist_lt hu', fun _ h => candParents_iff hu h,
    fun _ h => ⟨distA_le_dist_rho_add_one h, distA_lt_dist_rho_add_one hu h⟩⟩
end ForgetAlt.IKYA
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph}
theorem dist_lt_card {θ : Parity} {x : ExtV V} {n : ℕ} (h : dist G M θ x = n) :
    n < Fintype.card (ExtV V) := by
  obtain ⟨p, hp, -, hl⟩ := dist_attain (θ := θ) (x := x) (by rw [h]; exact ENat.natCast_lt_top n)
  rw [h] at hl; norm_cast at hl; subst hl
  exact hp.1.length_lt
theorem exists_nat_of_ne_top {a : ℕ∞} (h : a ≠ ⊤) : ∃ n : ℕ, a = n :=
  ⟨a.toNat, (ENat.natCast_toNat h).symm⟩
theorem distA_f : distA G M (.f : ExtV V) = 0 := by
  unfold distA; rw [dist_odd_f, dist_even_f]; simp
theorem alpha_f : alpha G M (.f : ExtV V) = .even := by
  unfold alpha; rw [dist_odd_f, dist_even_f]; simp
theorem eq_f_of_distA_zero {x : ExtV V} (h : distA G M x = 0) : x = .f := by
  have h' : dist G M (alpha G M x) x = ((0 : ℕ) : ℕ∞) := by rw [dist_alpha, h]; rfl
  obtain ⟨p, -, -, hl⟩ :=
    dist_attain (θ := alpha G M x) (x := x) (by rw [h']; exact ENat.natCast_lt_top 0)
  rw [h'] at hl; norm_cast at hl
  exact (Walk.eq_of_length_eq_zero hl).symm
theorem parity_distA {x : ExtV V} {n : ℕ} (h : distA G M x = n) : parityOf n = alpha G M x := by
  rw [← dist_alpha] at h; exact dist_parity h
theorem parity_distB {x : ExtV V} {n : ℕ} (h : distB G M x = n) : parityOf n = beta G M x := by
  rw [← dist_beta] at h; exact dist_parity h
theorem beta_eq (x : ExtV V) : beta G M x = (alpha G M x).flip := rfl
theorem parity_cases (θ : Parity) (x : ExtV V) : θ = alpha G M x ∨ θ = beta G M x := by
  unfold beta; cases θ <;> cases alpha G M x <;> simp [Parity.flip]
theorem dist_cases (θ : Parity) (x : ExtV V) :
    dist G M θ x = distA G M x ∨ dist G M θ x = distB G M x := by
  rcases parity_cases (G := G) (M := M) θ x with h | h <;> subst h
  · left; exact dist_alpha x
  · right; exact dist_beta x
theorem odd_of_parity_odd {n : ℕ} (h : parityOf n = .odd) : n % 2 = 1 :=
  (parityOf_eq_odd_iff n).1 h
theorem even_of_parity_even {n : ℕ} (h : parityOf n = .even) : n % 2 = 0 := by
  have : ¬ n % 2 = 1 := fun h' => by rw [(parityOf_eq_odd_iff n).2 h'] at h; cases h
  omega
theorem vlevelV_def (x : ExtV V) : vlevelV G M x = distA G M x + distB G M x := rfl
theorem vlevelV_odd {x : ExtV V} {n : ℕ} (h : vlevelV G M x = n) : n % 2 = 1 := by
  rw [vlevelV_eq] at h
  have h1 : dist G M .odd x ≠ ⊤ := fun h' => by rw [h'] at h; simp at h
  have h2 : dist G M .even x ≠ ⊤ := fun h' => by rw [h'] at h; simp at h
  obtain ⟨a, ha⟩ := exists_nat_of_ne_top h1
  obtain ⟨b, hb⟩ := exists_nat_of_ne_top h2
  have pa := odd_of_parity_odd (dist_parity ha)
  have pb := even_of_parity_even (dist_parity hb)
  rw [ha, hb] at h; norm_cast at h; omega
theorem vlevelE_odd {y z : ExtV V} {n : ℕ} (h : vlevelE G M s(y, z) = n) : n % 2 = 1 := by
  rw [vlevelE_mk] at h
  set ρ := rho G M s(y, z)
  have h1 : dist G M ρ y ≠ ⊤ := fun h' => by rw [h'] at h; simp at h
  have h2 : dist G M ρ z ≠ ⊤ := fun h' => by rw [h'] at h; simp at h
  obtain ⟨a, ha⟩ := exists_nat_of_ne_top h1
  obtain ⟨b, hb⟩ := exists_nat_of_ne_top h2
  have pa := dist_parity ha
  have pb := dist_parity hb
  have : a % 2 = b % 2 := (parityOf_eq_iff a b).1 (pa.trans pb.symm)
  rw [ha, hb] at h; norm_cast at h; omega
theorem vlevelE_symm (y z : ExtV V) : vlevelE G M s(y, z) = vlevelE G M s(z, y) := by
  rw [Sym2.eq_swap]
theorem rho_symm (y z : ExtV V) : rho G M s(y, z) = rho G M s(z, y) := by
  rw [Sym2.eq_swap]
theorem l319_1 {x y : ExtV V} (h : (extGraph G M).Adj y x) :
    distA G M x ≤ dist G M (rho G M s(y, x)) y + 1 :=
  distA_le_dist_rho_add_one h
theorem l319_3a {x y : ExtV V} (h : (extGraph G M).Adj y x) (hr : rho G M s(y, x) = beta G M x) :
    vlevelV G M x ≤ vlevelE G M s(y, x) := by
  rw [vlevelV_def, vlevelE_mk, hr, dist_beta]
  have := l319_1 h
  rw [hr] at this
  calc distA G M x + distB G M x ≤ (dist G M (beta G M x) y + 1) + distB G M x := by gcongr
    _ = dist G M (beta G M x) y + distB G M x + 1 := by ring
theorem l319_3b {x y : ExtV V} (h : (extGraph G M).Adj y x) (hr : rho G M s(y, x) = alpha G M x) :
    2 * distA G M x + 1 ≤ vlevelE G M s(y, x) := by
  rw [vlevelE_mk, hr, dist_alpha]
  by_cases hy : dist G M (alpha G M x) y = ⊤
  · rw [hy]; simp
  obtain ⟨m, hm⟩ := exists_nat_of_ne_top hy
  have h1 := l319_1 h
  rw [hr, hm] at h1
  have hA : distA G M x ≠ ⊤ := fun h' => by rw [h'] at h1; simp at h1
  obtain ⟨a, ha⟩ := exists_nat_of_ne_top hA
  have pm := dist_parity hm
  have pa := parity_distA ha
  have hpar : m % 2 = a % 2 := (parityOf_eq_iff m a).1 (pm.trans pa.symm)
  rw [ha] at h1 ⊢; rw [hm]
  have : a ≤ m + 1 := by exact_mod_cast h1
  have : a ≤ m := by omega
  have : 2 * a + 1 ≤ m + a + 1 := by omega
  exact_mod_cast this
theorem l319_2 {y z : ExtV V} (h : (extGraph G M).Adj y z) {k : ℕ}
    (hv : vlevelE G M s(y, z) = (2 * k + 1 : ℕ)) : distA G M y ≤ k := by
  rw [vlevelE_mk] at hv
  set ρ := rho G M s(y, z) with hρ
  have hnt : ((2 * k + 1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.coe_ne_top _
  have h1 : dist G M ρ y ≠ ⊤ := fun h' => hnt (by rw [← hv, h']; simp)
  have h2 : dist G M ρ z ≠ ⊤ := fun h' => hnt (by rw [← hv, h']; simp)
  obtain ⟨a, ha⟩ := exists_nat_of_ne_top h1
  obtain ⟨b, hb⟩ := exists_nat_of_ne_top h2
  rw [ha, hb] at hv; norm_cast at hv
  have e1 : distA G M y ≤ a := ha ▸ distA_le_dist ρ y
  have e2 := l319_1 h.symm
  rw [← rho_symm, ← hρ, hb] at e2
  rcases le_or_gt a k with hk | hk
  · exact e1.trans (by exact_mod_cast hk)
  · refine e2.trans ?_
    have : b + 1 ≤ k := by omega
    exact_mod_cast this
theorem reach_of_dist {θ : Parity} {x : ExtV V} (h : dist G M θ x ≠ ⊤) : Reach G M x :=
  lt_of_le_of_lt (distA_le_dist θ x) (lt_top_iff_ne_top.2 h)
theorem candParents_nonempty {x : ExtV V} (hx : Reach G M x) (hxf : x ≠ .f) :
    ∃ p, p ∈ candParents G M x := by
  have h1 : dist G M (alpha G M x) x < ⊤ := by rw [dist_alpha]; exact hx
  obtain ⟨p, hp, hpar, hl⟩ := dist_attain h1
  have hnil : ¬ p.Nil := fun h => hxf h.eq.symm
  have hadj := p.adj_penultimate hnil
  have heq : p.dropLast.concat hadj = p := Walk.concat_dropLast hadj
  refine ⟨p.penultimate, p.dropLast, hadj, ?_⟩
  rw [heq, isAltPath_iff_AP, ← dist_alpha]
  exact ⟨hp, hpar, hl⟩
noncomputable def ext (A : ExtV V → ℕ∞) (par : ExtV V → ExtV V) : ExtV V → ExtV V :=
  open Classical in
  fun u => if A u ≠ ⊤ then par u else if h : ∃ p, p ∈ candParents G M u then h.choose else u
theorem ext_of_ne {A : ExtV V → ℕ∞} {par : ExtV V → ExtV V} {u : ExtV V} (h : A u ≠ ⊤) :
    ext (G := G) (M := M) A par u = par u := by
  unfold ext; rw [if_pos h]
theorem ext_isABT {A : ExtV V → ℕ∞} {par : ExtV V → ExtV V}
    (hpar : ∀ v, A v ≠ ⊤ → v ≠ .f → par v ∈ candParents G M v) :
    IsABT G M (ext (G := G) (M := M) A par) := by
  intro v hvf hv
  by_cases hA : A v ≠ ⊤
  · rw [ext_of_ne hA]; exact hpar v hA hvf
  · have hne := candParents_nonempty hv hvf
    unfold ext; rw [if_neg hA, dif_pos hne]; exact hne.choose_spec
theorem parT_f' (par : ExtV V → ExtV V) : parT par .f = .f := rfl
theorem parT_of_ne' (par : ExtV V → ExtV V) {v : ExtV V} (hv : v ≠ .f) : parT par v = par v := by
  cases v
  · exact absurd rfl hv
  · rfl
  · rfl
theorem parT_ext {A : ExtV V → ℕ∞} {par : ExtV V → ExtV V} {u : ExtV V} (h : A u ≠ ⊤) :
    parT (ext (G := G) (M := M) A par) u = parT par u := by
  by_cases hf : u = .f
  · subst hf; rfl
  · rw [parT_of_ne' _ hf, parT_of_ne' _ hf, ext_of_ne h]
theorem iterate_ext {A : ExtV V → ℕ∞} {par : ExtV V → ExtV V}
    (hcl : ∀ u, A u ≠ ⊤ → A (parT par u) ≠ ⊤) (k : ℕ) {u : ExtV V} (h : A u ≠ ⊤) :
    (parT (ext (G := G) (M := M) A par))^[k] u = (parT par)^[k] u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, parT_ext h]
    exact ih (hcl u h)
noncomputable def mieOf (T : ExtV V → ExtV V) (t : ExtV V) : Sym2 (ExtV V) :=
  open Classical in
  if h : ∃ e, IsIncoming G M T t e then
    (Finset.exists_min_image (Finset.univ.filter (IsIncoming G M T t)) (level G M)
      (by obtain ⟨e, he⟩ := h; exact ⟨e, by simpa using he⟩)).choose
  else s(t, t)
theorem mieOf_spec (T : ExtV V → ExtV V) : MIEChoice G M T (mieOf (G := G) (M := M) T) := by
  classical
  intro t h
  unfold mieOf
  rw [dif_pos h]
  have hs := (Finset.exists_min_image (Finset.univ.filter (IsIncoming G M T t)) (level G M)
      (by obtain ⟨e, he⟩ := h; exact ⟨e, by simpa using he⟩)).choose_spec
  refine ⟨by simpa using hs.1, fun e' he' => hs.2 e' (by simpa using he')⟩
end ForgetAlt.FA.CDM
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA ForgetAlt.FA.ACD SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : G.Subgraph)
def EdgeOK (s : St V) (y z : ExtV V) : Prop :=
  (extGraph G M).Adj y z ∧ s.A y ≠ ⊤ ∧ s.A z ≠ ⊤ ∧ s.par y ≠ z ∧ s.par z ≠ y
def Decided (s : St V) (v : ExtV V) : Prop := s.D (ubeta s v) v ≠ ⊤
structure Inv (s : St V) : Prop where
  snd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v
  aeq : ∀ v, s.A v ≠ ⊤ → s.A v = distA G M v
  dalpha : ∀ v, s.A v ≠ ⊤ → s.D (parityOf (s.A v).toNat) v = s.A v
  undisc : ∀ v θ, s.A v = ⊤ → s.D θ v = ⊤
  parC : ∀ v, s.A v ≠ ⊤ → v ≠ .f → s.par v ∈ candParents G M v
  parD : ∀ v, s.A v ≠ ⊤ → s.A (s.par v) ≠ ⊤
  parf : s.par .f = .f
  compA : ∀ v, 2 * distA G M v < s.cur → s.A v ≠ ⊤
  compB : ∀ v, vlevelV G M v < s.cur → Decided s v
  topD : ∀ u, Decided s u → s.top u = s.top (s.par u)
  topU : ∀ u, ¬ Decided s u → s.top u = u
  topT : ∀ u, ¬ Decided s (s.top u)
  qd : ∀ b v p k, (b, Ent.disc v p k) ∈ s.Q → b = 2 * k ∧
    ((v = .f ∧ p = .f ∧ k = 0) ∨
      ∃ j : ℕ, k = j + 1 ∧ (extGraph G M).Adj p v ∧ s.D (rho G M s(p, v)) p = j)
  qdc : ∀ v p (j : ℕ), s.A v = ⊤ → (extGraph G M).Adj p v → s.D (rho G M s(p, v)) p = j →
    (2 * (j + 1), Ent.disc v p (j + 1)) ∈ s.Q
  qdf : s.A .f = ⊤ → ((0 : ℕ), Ent.disc .f .f 0) ∈ s.Q
  qe : ∀ b y z, (b, Ent.edge y z) ∈ s.Q → EdgeOK G M s y z ∧ vlevelE G M s(y, z) = b
  ins : ∀ y z, (extGraph G M).Adj y z → s.A y ≠ ⊤ → s.A z ≠ ⊤ →
    s.D (rho G M s(y, z)) y ≠ ⊤ → s.D (rho G M s(y, z)) z ≠ ⊤ → s.par y ≠ z → s.par z ≠ y →
    s(y, z) ∈ s.ins
  proc : ∀ y z, s(y, z) ∈ s.ins →
    (∃ b, (b, Ent.edge y z) ∈ s.Q ∨ (b, Ent.edge z y) ∈ s.Q) ∨
    (∃ w, s.walk = some (s.top y, s.top z, w) ∨ s.walk = some (s.top z, s.top y, w)) ∨
    s.top y = s.top z
  walk : ∀ x0 y0 w, s.walk = some (x0, y0, w) → w = s.cur ∧
    ∃ a b, EdgeOK G M s a b ∧ vlevelE G M s(a, b) = w ∧ x0 = s.top a ∧ y0 = s.top b
variable {G M}
variable {s : St V}
theorem reach_of_A (hI : Inv G M s) {v : ExtV V} (h : s.A v ≠ ⊤) : Reach G M v := by
  unfold Reach; rw [← hI.aeq v h]; exact lt_top_iff_ne_top.2 h
theorem parity_A (hI : Inv G M s) {v : ExtV V} (h : s.A v ≠ ⊤) :
    parityOf (s.A v).toNat = alpha G M v := by
  apply parity_distA
  rw [← hI.aeq v h, ENat.natCast_toNat h]
theorem ubeta_eq (hI : Inv G M s) {v : ExtV V} (h : s.A v ≠ ⊤) : ubeta s v = beta G M v := by
  unfold ubeta; rw [parity_A hI h]; rfl
theorem D_alpha (hI : Inv G M s) {v : ExtV V} (h : s.A v ≠ ⊤) :
    s.D (alpha G M v) v = distA G M v := by
  rw [← parity_A hI h, hI.dalpha v h, hI.aeq v h]
theorem decided_A (hI : Inv G M s) {v : ExtV V} (h : Decided s v) : s.A v ≠ ⊤ := by
  intro hA; exact h (hI.undisc v _ hA)
theorem decided_iff (hI : Inv G M s) {v : ExtV V} (h : s.A v ≠ ⊤) :
    Decided s v ↔ s.D (beta G M v) v ≠ ⊤ := by
  unfold Decided; rw [ubeta_eq hI h]
theorem D_beta (hI : Inv G M s) {v : ExtV V} (h : Decided s v) :
    s.D (beta G M v) v = distB G M v := by
  have hA := decided_A hI h
  have h' := (decided_iff hI hA).1 h
  rw [hI.snd _ _ h', dist_beta]
theorem decided_ne_f (hI : Inv G M s) {v : ExtV V} (h : Decided s v) : v ≠ .f := by
  rintro rfl
  have := D_beta hI h
  rw [distB_f] at this
  exact (decided_iff hI (decided_A hI h)).1 h this
theorem decided_distB (hI : Inv G M s) {v : ExtV V} (h : Decided s v) : distB G M v ≠ ⊤ := by
  rw [← D_beta hI h]; exact (decided_iff hI (decided_A hI h)).1 h
theorem parT_A (hI : Inv G M s) {u : ExtV V} (h : s.A u ≠ ⊤) : s.A (parT s.par u) ≠ ⊤ := by
  by_cases hf : u = .f
  · subst hf; exact h
  · rw [parT_of_ne' _ hf]; exact hI.parD u h
theorem parT_lt (hI : Inv G M s) {u : ExtV V} (h : s.A u ≠ ⊤) (hf : u ≠ .f) :
    distA G M (parT s.par u) < distA G M u := by
  rw [parT_of_ne' _ hf]; exact candParents_dist_lt (hI.parC u h hf)
theorem iter_A (hI : Inv G M s) (k : ℕ) {u : ExtV V} (h : s.A u ≠ ⊤) :
    s.A ((parT s.par)^[k] u) ≠ ⊤ ∧
      ((parT s.par)^[k] u = u ∨ distA G M ((parT s.par)^[k] u) < distA G M u) := by
  induction k with
  | zero => exact ⟨h, Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hr, hor⟩ := ih
    set w := (parT s.par)^[k] u
    refine ⟨parT_A hI hr, ?_⟩
    by_cases hf : w = .f
    · rw [hf, parT_f']; rw [hf] at hor; exact hor
    · right
      have := parT_lt hI hr hf
      rcases hor with h' | h'
      · rw [h'] at this ⊢; exact this
      · exact this.trans h'
theorem iter_le (hI : Inv G M s) (k : ℕ) {u : ExtV V} (h : s.A u ≠ ⊤) :
    distA G M ((parT s.par)^[k] u) ≤ distA G M u := by
  rcases (iter_A hI k h).2 with h' | h'
  · rw [h']
  · exact h'.le
theorem top_chain (hI : Inv G M s) (u : ExtV V) :
    ∃ j, (parT s.par)^[j] u = s.top u ∧ ∀ i < j, Decided s ((parT s.par)^[i] u) := by
  induction hd : distA G M u using WellFoundedLT.induction generalizing u with
  | _ a ih =>
    by_cases hdec : Decided s u
    · have hA := decided_A hI hdec
      have hf := decided_ne_f hI hdec
      have hlt := parT_lt hI hA hf
      rw [hd] at hlt
      obtain ⟨j, hj1, hj2⟩ := ih _ hlt (parT s.par u) rfl
      refine ⟨j + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, hj1, parT_of_ne' _ hf, ← hI.topD u hdec]
      · intro i hi
        cases i with
        | zero => exact hdec
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact hj2 i (by omega)
    · exact ⟨0, (hI.topU u hdec).symm, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
theorem top_A (hI : Inv G M s) {u : ExtV V} (h : s.A u ≠ ⊤) : s.A (s.top u) ≠ ⊤ := by
  obtain ⟨j, hj, -⟩ := top_chain hI u
  rw [← hj]; exact (iter_A hI j h).1
theorem top_le (hI : Inv G M s) {u : ExtV V} (h : s.A u ≠ ⊤) :
    distA G M (s.top u) ≤ distA G M u := by
  obtain ⟨j, hj, -⟩ := top_chain hI u
  rw [← hj]; exact iter_le hI j h
theorem A_lt_iff (hI : Inv G M s) {x y : ExtV V} (hx : s.A x ≠ ⊤) (hy : s.A y ≠ ⊤) :
    s.A x < s.A y ↔ distA G M x < distA G M y := by
  rw [hI.aeq x hx, hI.aeq y hy]
theorem sep (hI : Inv G M s) {a b : ExtV V} (ha : s.A a ≠ ⊤) (hb : s.A b ≠ ⊤)
    (hne : s.top a ≠ s.top b) (hle : ¬ s.A (s.top a) < s.A (s.top b)) :
    ¬ ∃ k, (parT s.par)^[k] b = s.top a := by
  rintro ⟨i, hi⟩
  obtain ⟨J, hJ1, hJ2⟩ := top_chain hI b
  by_cases hiJ : i < J
  · have := hJ2 i hiJ
    rw [hi] at this
    exact hI.topT a this
  · have hsplit : (parT s.par)^[i] b = (parT s.par)^[i - J] ((parT s.par)^[J] b) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [hJ1, hi] at hsplit
    have hyA := top_A hI hb
    rcases (iter_A hI (i - J) hyA).2 with h' | h'
    · rw [← hsplit] at h'; exact hne h'
    · rw [← hsplit] at h'
      exact hle ((A_lt_iff hI (top_A hI ha) hyA).2 h')
theorem ext_ABT (hI : Inv G M s) : IsABT G M (ext (G := G) (M := M) s.A s.par) :=
  ext_isABT hI.parC
theorem iter_ext (hI : Inv G M s) (k : ℕ) {u : ExtV V} (h : s.A u ≠ ⊤) :
    (parT (ext (G := G) (M := M) s.A s.par))^[k] u = (parT s.par)^[k] u :=
  iterate_ext (fun _ hu => parT_A hI hu) k h
theorem inSubtree_iff (hI : Inv G M s) {t u : ExtV V} (h : s.A u ≠ ⊤) :
    InSubtree G M (ext (G := G) (M := M) s.A s.par) t u ↔ ∃ k, (parT s.par)^[k] u = t := by
  unfold InSubtree
  constructor
  · rintro ⟨-, k, hk⟩; exact ⟨k, by rw [← iter_ext hI k h]; exact hk⟩
  · rintro ⟨k, hk⟩; exact ⟨reach_of_A hI h, k, by rw [iter_ext hI k h]; exact hk⟩
theorem not_tree_edge (hI : Inv G M s) {a b : ExtV V} (hab : EdgeOK G M s a b) :
    ¬ IsTreeEdge G M (ext (G := G) (M := M) s.A s.par) s(a, b) := by
  rintro ⟨v, -, -, hv⟩
  obtain ⟨-, ha, hb, h1, h2⟩ := hab
  rcases Sym2.eq_iff.1 hv with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [← h3, ext_of_ne ha] at h4; exact h1 h4.symm
  · rw [← h4, ext_of_ne hb] at h3; exact h2 h3.symm
theorem incoming_of_sep (hI : Inv G M s) {a b x : ExtV V} (hab : EdgeOK G M s a b)
    (hxa : ∃ k, (parT s.par)^[k] a = x) (hxb : ¬ ∃ k, (parT s.par)^[k] b = x) :
    IsIncoming G M (ext (G := G) (M := M) s.A s.par) x s(a, b) := by
  refine ⟨hab.1, not_tree_edge hI hab, b, a, Sym2.eq_swap, ?_, ?_⟩
  · rw [inSubtree_iff hI hab.2.2.1]; exact hxb
  · rw [inSubtree_iff hI hab.2.1]; exact hxa
theorem top_anc (hI : Inv G M s) (u : ExtV V) : ∃ k, (parT s.par)^[k] u = s.top u := by
  obtain ⟨j, hj, -⟩ := top_chain hI u; exact ⟨j, hj⟩
end ForgetAlt.FA.CDM
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA ForgetAlt.FA.ACD SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} {mp : ℕ}
variable {s : St V} {v : ExtV V} {θ : Parity}
theorem notify_Q : (notify G M mp s v θ).Q = s.Q + ∑ x, newEnt G M mp s v θ x := rfl
theorem mem_notify_Q {e : ℕ × Ent V} :
    e ∈ (notify G M mp s v θ).Q ↔ e ∈ s.Q ∨ ∃ x, e ∈ newEnt G M mp s v θ x := by
  rw [notify_Q, Multiset.mem_add, Multiset.mem_sum]
  simp
theorem mem_notify_ins {e : Sym2 (ExtV V)} :
    e ∈ (notify G M mp s v θ).ins ↔ e ∈ s.ins ∨ ∃ x, edgeCond G M mp s v θ x ∧ e = s(v, x) := by
  show e ∈ s.ins ∪ _ ↔ _
  rw [Set.mem_union, Set.mem_setOf_eq]
theorem mem_newEnt {x : ExtV V} {e : ℕ × Ent V} (h : e ∈ newEnt G M mp s v θ x) :
    ((extGraph G M).Adj v x ∧ rho G M s(v, x) = θ ∧ s.A x = ⊤ ∧
        e = (max (2 * ((s.D θ v).toNat + 1)) s.cur, Ent.disc x v ((s.D θ v).toNat + 1))) ∨
      (edgeCond G M mp s v θ x ∧ e = (max (vol s θ v x) s.cur, Ent.edge v x)) := by
  classical
  unfold newEnt at h
  split_ifs at h with h1 h2
  · left; rw [Multiset.mem_singleton] at h; exact ⟨h1.1, h1.2.1, h1.2.2.1, h⟩
  · right; rw [Multiset.mem_singleton] at h; exact ⟨h2, h⟩
  · simp at h
theorem newEnt_disc {x : ExtV V} (hadj : (extGraph G M).Adj v x) (hr : rho G M s(v, x) = θ)
    (hA : s.A x = ⊤) (hm : 2 * ((s.D θ v).toNat + 1) ≤ mp) :
    (max (2 * ((s.D θ v).toNat + 1)) s.cur, Ent.disc x v ((s.D θ v).toNat + 1)) ∈
      newEnt G M mp s v θ x := by
  classical
  unfold newEnt
  rw [if_pos ⟨hadj, hr, hA, hm⟩]; exact Multiset.mem_singleton_self _
theorem newEnt_edge {x : ExtV V} (h : edgeCond G M mp s v θ x) :
    (max (vol s θ v x) s.cur, Ent.edge v x) ∈ newEnt G M mp s v θ x := by
  classical
  unfold newEnt
  rw [if_neg (fun h' => h.2.2.1 h'.2.2.1), if_pos h]; exact Multiset.mem_singleton_self _
section transfer
variable (hr : ∃ r : ℕ, s.D θ v = r)
theorem toNat_of_eq {a : ℕ∞} {r : ℕ} (h : a = r) : a.toNat = r := by rw [h]; rfl
theorem qd_notify
    (hqd : ∀ b v' p k, (b, Ent.disc v' p k) ∈ s.Q → b = 2 * k ∧
      ((v' = .f ∧ p = .f ∧ k = 0) ∨
        ∃ j : ℕ, k = j + 1 ∧ (extGraph G M).Adj p v' ∧ s.D (rho G M s(p, v')) p = j))
    {r : ℕ} (hDr : s.D θ v = r) (hcd : s.cur ≤ 2 * (r + 1)) :
    ∀ b v' p k, (b, Ent.disc v' p k) ∈ (notify G M mp s v θ).Q → b = 2 * k ∧
      ((v' = .f ∧ p = .f ∧ k = 0) ∨
        ∃ j : ℕ, k = j + 1 ∧ (extGraph G M).Adj p v' ∧ s.D (rho G M s(p, v')) p = j) := by
  intro b v' p k h
  rcases mem_notify_Q.1 h with h | ⟨x, hx⟩
  · exact hqd b v' p k h
  · rcases mem_newEnt hx with ⟨hadj, hrho, -, he⟩ | ⟨-, he⟩
    · rw [toNat_of_eq hDr] at he
      simp only [Prod.mk.injEq, Ent.disc.injEq] at he
      obtain ⟨hb, rfl, rfl, rfl⟩ := he
      refine ⟨by rw [hb]; exact max_eq_left hcd, Or.inr ⟨r, rfl, hadj, ?_⟩⟩
      rw [hrho, hDr]
    · simp at he
theorem qdc_notify (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp)
    (hsnd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v)
    (hqdc : ∀ v' p (j : ℕ), s.A v' = ⊤ → (extGraph G M).Adj p v' →
      s.D (rho G M s(p, v')) p = j →
      (p = v ∧ rho G M s(p, v') = θ) ∨ (2 * (j + 1), Ent.disc v' p (j + 1)) ∈ s.Q)
    {r : ℕ} (hDr : s.D θ v = r) (hcd : s.cur ≤ 2 * (r + 1)) :
    ∀ v' p (j : ℕ), s.A v' = ⊤ → (extGraph G M).Adj p v' → s.D (rho G M s(p, v')) p = j →
      (2 * (j + 1), Ent.disc v' p (j + 1)) ∈ (notify G M mp s v θ).Q := by
  intro v' p j hA hadj hD
  rcases hqdc v' p j hA hadj hD with ⟨rfl, hrho⟩ | h
  · rw [hrho, hDr] at hD
    have hj : r = j := by exact_mod_cast hD
    subst hj
    have hd : dist G M θ p = (r : ℕ∞) := by
      rw [← hsnd θ p (by rw [hDr]; exact ENat.coe_ne_top r)]; exact hDr
    have hlt := dist_lt_card hd
    have hm : 2 * ((s.D θ p).toNat + 1) ≤ mp := by rw [toNat_of_eq hDr]; omega
    have := newEnt_disc hadj hrho hA hm
    rw [toNat_of_eq hDr, max_eq_left hcd] at this
    exact mem_notify_Q.2 (Or.inr ⟨v', this⟩)
  · exact mem_notify_Q.2 (Or.inl h)
theorem qdf_notify (h : s.A .f = ⊤ → ((0 : ℕ), Ent.disc .f .f 0) ∈ s.Q) :
    (notify G M mp s v θ).A .f = ⊤ → ((0 : ℕ), Ent.disc .f .f 0) ∈ (notify G M mp s v θ).Q :=
  fun hA => mem_notify_Q.2 (Or.inl (h hA))
theorem vol_eq (hsnd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v) {x : ExtV V}
    (hv : s.D θ v ≠ ⊤) (hx : s.D θ x ≠ ⊤) (hrho : rho G M s(v, x) = θ) :
    vlevelE G M s(v, x) = (vol s θ v x : ℕ∞) := by
  rw [vlevelE_mk, hrho, ← hsnd θ v hv, ← hsnd θ x hx]
  unfold vol
  push_cast
  rw [ENat.natCast_toNat hv, ENat.natCast_toNat hx]
theorem qe_notify
    (hqe : ∀ b y z, (b, Ent.edge y z) ∈ s.Q → EdgeOK G M s y z ∧ vlevelE G M s(y, z) = b)
    (hsnd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v) (hvA : s.A v ≠ ⊤)
    (hvD : s.D θ v ≠ ⊤)
    (hce : ∀ x, edgeCond G M mp s v θ x → s.cur ≤ vol s θ v x) :
    ∀ b y z, (b, Ent.edge y z) ∈ (notify G M mp s v θ).Q →
      EdgeOK G M (notify G M mp s v θ) y z ∧ vlevelE G M s(y, z) = b := by
  intro b y z h
  rcases mem_notify_Q.1 h with h | ⟨x, hx⟩
  · exact hqe b y z h
  · rcases mem_newEnt hx with ⟨-, -, -, he⟩ | ⟨hc, he⟩
    · simp at he
    · simp only [Prod.mk.injEq, Ent.edge.injEq] at he
      obtain ⟨hb, rfl, rfl⟩ := he
      have hcur := hce _ hc
      obtain ⟨hadj, hrho, hA, hD, h1, h2, -, -⟩ := hc
      refine ⟨⟨hadj, hvA, hA, h1, h2⟩, ?_⟩
      rw [hb, max_eq_left hcur]
      exact vol_eq hsnd hvD hD hrho
theorem vol_le (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp)
    (hsnd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v) {x : ExtV V}
    (hv : s.D θ v ≠ ⊤) (hx : s.D θ x ≠ ⊤) : vol s θ v x ≤ mp := by
  unfold vol
  obtain ⟨a, ha⟩ := exists_nat_of_ne_top hv
  obtain ⟨b, hb⟩ := exists_nat_of_ne_top hx
  have h1 := dist_lt_card ((hsnd θ v hv).symm.trans ha)
  have h2 := dist_lt_card ((hsnd θ x hx).symm.trans hb)
  rw [toNat_of_eq ha, toNat_of_eq hb]
  omega
theorem ins_notify (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp)
    (hsnd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v)
    (hins : ∀ y z, (extGraph G M).Adj y z → s.A y ≠ ⊤ → s.A z ≠ ⊤ →
      s.D (rho G M s(y, z)) y ≠ ⊤ → s.D (rho G M s(y, z)) z ≠ ⊤ → s.par y ≠ z → s.par z ≠ y →
      s(y, z) ∈ s.ins ∨ (y = v ∧ rho G M s(y, z) = θ) ∨ (z = v ∧ rho G M s(y, z) = θ)) :
    ∀ y z, (extGraph G M).Adj y z → s.A y ≠ ⊤ → s.A z ≠ ⊤ →
      s.D (rho G M s(y, z)) y ≠ ⊤ → s.D (rho G M s(y, z)) z ≠ ⊤ → s.par y ≠ z → s.par z ≠ y →
      s(y, z) ∈ (notify G M mp s v θ).ins := by
  intro y z hadj hy hz hDy hDz h1 h2
  have key : ∀ x, (extGraph G M).Adj v x → s.A x ≠ ⊤ → rho G M s(v, x) = θ →
      s.D θ v ≠ ⊤ → s.D θ x ≠ ⊤ → s.par v ≠ x → s.par x ≠ v →
      s(v, x) ∈ (notify G M mp s v θ).ins := by
    intro x hadj' hx hrho hDv hDx h1' h2'
    by_cases hin : s(v, x) ∈ s.ins
    · exact mem_notify_ins.2 (Or.inl hin)
    · exact mem_notify_ins.2 (Or.inr ⟨x, ⟨hadj', hrho, hx, hDx, h1', h2', hin,
        vol_le hmp hsnd hDv hDx⟩, rfl⟩)
  rcases hins y z hadj hy hz hDy hDz h1 h2 with h | ⟨rfl, hrho⟩ | ⟨rfl, hrho⟩
  · exact mem_notify_ins.2 (Or.inl h)
  · rw [hrho] at hDy hDz; exact key z hadj hz hrho hDy hDz h1 h2
  · rw [Sym2.eq_swap]
    rw [rho_symm] at hrho hDy hDz
    rw [hrho] at hDy hDz
    exact key y hadj.symm hy hrho hDz hDy h2 h1
theorem proc_notify
    (hproc : ∀ y z, s(y, z) ∈ s.ins →
      (∃ b, (b, Ent.edge y z) ∈ s.Q ∨ (b, Ent.edge z y) ∈ s.Q) ∨
      (∃ w, s.walk = some (s.top y, s.top z, w) ∨ s.walk = some (s.top z, s.top y, w)) ∨
      s.top y = s.top z) :
    ∀ y z, s(y, z) ∈ (notify G M mp s v θ).ins →
      (∃ b, (b, Ent.edge y z) ∈ (notify G M mp s v θ).Q ∨
        (b, Ent.edge z y) ∈ (notify G M mp s v θ).Q) ∨
      (∃ w, s.walk = some (s.top y, s.top z, w) ∨ s.walk = some (s.top z, s.top y, w)) ∨
      s.top y = s.top z := by
  intro y z h
  rcases mem_notify_ins.1 h with h | ⟨x, hc, he⟩
  · rcases hproc y z h with ⟨b, hb⟩ | h | h
    · left; exact ⟨b, hb.imp (fun h => mem_notify_Q.2 (Or.inl h))
        (fun h => mem_notify_Q.2 (Or.inl h))⟩
    · right; left; exact h
    · right; right; exact h
  · left
    have hm : (max (vol s θ v x) s.cur, Ent.edge v x) ∈ (notify G M mp s v θ).Q :=
      mem_notify_Q.2 (Or.inr ⟨x, newEnt_edge hc⟩)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, Or.inl hm⟩
    · exact ⟨_, Or.inr hm⟩
theorem decided_notify {u : ExtV V} : Decided (notify G M mp s v θ) u ↔ Decided s u := Iff.rfl
theorem edgeOK_notify {y z : ExtV V} : EdgeOK G M (notify G M mp s v θ) y z ↔ EdgeOK G M s y z :=
  Iff.rfl
theorem inv_notify (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp) {r : ℕ}
    (hsnd : ∀ θ v, s.D θ v ≠ ⊤ → s.D θ v = dist G M θ v)
    (haeq : ∀ v, s.A v ≠ ⊤ → s.A v = distA G M v)
    (hdalpha : ∀ v, s.A v ≠ ⊤ → s.D (parityOf (s.A v).toNat) v = s.A v)
    (hundisc : ∀ v θ, s.A v = ⊤ → s.D θ v = ⊤)
    (hparC : ∀ v, s.A v ≠ ⊤ → v ≠ .f → s.par v ∈ candParents G M v)
    (hparD : ∀ v, s.A v ≠ ⊤ → s.A (s.par v) ≠ ⊤)
    (hparf : s.par .f = .f)
    (hcompA : ∀ v, 2 * distA G M v < s.cur → s.A v ≠ ⊤)
    (hcompB : ∀ v, vlevelV G M v < s.cur → Decided s v)
    (htopD : ∀ u, Decided s u → s.top u = s.top (s.par u))
    (htopU : ∀ u, ¬ Decided s u → s.top u = u)
    (htopT : ∀ u, ¬ Decided s (s.top u))
    (hqd : ∀ b v' p k, (b, Ent.disc v' p k) ∈ s.Q → b = 2 * k ∧
      ((v' = .f ∧ p = .f ∧ k = 0) ∨
        ∃ j : ℕ, k = j + 1 ∧ (extGraph G M).Adj p v' ∧ s.D (rho G M s(p, v')) p = j))
    (hqdc : ∀ v' p (j : ℕ), s.A v' = ⊤ → (extGraph G M).Adj p v' →
      s.D (rho G M s(p, v')) p = j →
      (p = v ∧ rho G M s(p, v') = θ) ∨ (2 * (j + 1), Ent.disc v' p (j + 1)) ∈ s.Q)
    (hqdf : s.A .f = ⊤ → ((0 : ℕ), Ent.disc .f .f 0) ∈ s.Q)
    (hqe : ∀ b y z, (b, Ent.edge y z) ∈ s.Q → EdgeOK G M s y z ∧ vlevelE G M s(y, z) = b)
    (hins : ∀ y z, (extGraph G M).Adj y z → s.A y ≠ ⊤ → s.A z ≠ ⊤ →
      s.D (rho G M s(y, z)) y ≠ ⊤ → s.D (rho G M s(y, z)) z ≠ ⊤ → s.par y ≠ z → s.par z ≠ y →
      s(y, z) ∈ s.ins ∨ (y = v ∧ rho G M s(y, z) = θ) ∨ (z = v ∧ rho G M s(y, z) = θ))
    (hproc : ∀ y z, s(y, z) ∈ s.ins →
      (∃ b, (b, Ent.edge y z) ∈ s.Q ∨ (b, Ent.edge z y) ∈ s.Q) ∨
      (∃ w, s.walk = some (s.top y, s.top z, w) ∨ s.walk = some (s.top z, s.top y, w)) ∨
      s.top y = s.top z)
    (hwalk : ∀ x0 y0 w, s.walk = some (x0, y0, w) → w = s.cur ∧
      ∃ a b, EdgeOK G M s a b ∧ vlevelE G M s(a, b) = w ∧ x0 = s.top a ∧ y0 = s.top b)
    (hvA : s.A v ≠ ⊤) (hDr : s.D θ v = r) (hcd : s.cur ≤ 2 * (r + 1))
    (hce : ∀ x, edgeCond G M mp s v θ x → s.cur ≤ vol s θ v x) :
    Inv G M (notify G M mp s v θ) where
  snd := hsnd
  aeq := haeq
  dalpha := hdalpha
  undisc := hundisc
  parC := hparC
  parD := hparD
  parf := hparf
  compA := hcompA
  compB := fun u h => decided_notify.2 (hcompB u h)
  topD := fun u h => htopD u (decided_notify.1 h)
  topU := fun u h => htopU u (fun h' => h (decided_notify.2 h'))
  topT := fun u h => htopT u (decided_notify.1 h)
  qd := qd_notify hqd hDr hcd
  qdc := qdc_notify hmp hsnd hqdc hDr hcd
  qdf := qdf_notify hqdf
  qe := qe_notify hqe hsnd hvA (by rw [hDr]; exact ENat.coe_ne_top r) hce
  ins := ins_notify (s := s) (v := v) (θ := θ) hmp hsnd hins
  proc := proc_notify (s := s) (v := v) (θ := θ) hproc
  walk := fun x0 y0 w h => by
    obtain ⟨h1, a, b, h2, h3⟩ := hwalk x0 y0 w h
    exact ⟨h1, a, b, edgeOK_notify.2 h2, h3⟩
end transfer
end ForgetAlt.FA.CDM
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA ForgetAlt.FA.ACD SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} {mp : ℕ}
variable {s : St V}
theorem two_mul_lt_of_le {a : ℕ∞} {j : ℕ} (h : a ≤ j) : 2 * a < ((2 * (j + 1) : ℕ) : ℕ∞) := by
  obtain ⟨n, rfl⟩ := exists_nat_of_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top j) h)
  have : n ≤ j := by exact_mod_cast h
  have : 2 * n < 2 * (j + 1) := by omega
  exact_mod_cast this
theorem disc_facts (hI : Inv G M s) {v p : ExtV V} {k : ℕ}
    (hq : (s.cur, Ent.disc v p k) ∈ s.Q) (hA : s.A v = ⊤) :
    s.cur = 2 * k ∧ distA G M v = k ∧ alpha G M v = parityOf k ∧
      (v ≠ .f → p ∈ candParents G M v) ∧ (v = .f → p = .f) ∧ (s.A p ≠ ⊤ ∨ p = v) := by
  obtain ⟨hb, hcase⟩ := hI.qd _ _ _ _ hq
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, hadj, hD⟩
  · exact ⟨hb, distA_f, by rw [alpha_f]; rfl, fun h => absurd rfl h, fun _ => rfl, Or.inr rfl⟩
  · have hjt : ((j : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top j
    have hpA : s.A p ≠ ⊤ := fun h => by rw [hI.undisc p _ h] at hD; exact hjt hD.symm
    have hdist := hI.snd _ _ (by rw [hD]; exact hjt)
    rw [hD] at hdist
    obtain ⟨P, hP, hpar, hl⟩ := dist_attain (θ := rho G M s(p, v)) (x := p)
      (by rw [← hdist]; exact ENat.coe_lt_top j)
    rw [← hdist] at hl; norm_cast at hl
    have hge : ¬ 2 * distA G M v < ((2 * (j + 1) : ℕ) : ℕ∞) := by
      rw [← hb]; exact fun h => hI.compA v h hA
    have hv : v ∉ P.support := by
      intro hm
      have := distA_le_of_mem P hP hm
      rw [hl] at this
      exact hge (two_mul_lt_of_le this)
    have hrho : rho G M s(p, v) = parityOf P.length := by rw [hpar]
    have hAP : AP (P.concat hadj) := (AP_concat_iff P hadj).2 ⟨hP, hv, hrho⟩
    have hlen : (P.concat hadj).length = j + 1 := by rw [Walk.length_concat, hl]
    have hle : distA G M v ≤ ((j + 1 : ℕ) : ℕ∞) := by
      have := distA_le_length (P.concat hadj) hAP; rwa [hlen] at this
    have hdA : distA G M v = ((j + 1 : ℕ) : ℕ∞) := by
      refine le_antisymm hle ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_of_ne_top (ne_top_of_lt hlt)
      rw [hn] at hlt
      have : n < j + 1 := by exact_mod_cast hlt
      apply hge
      rw [hn]
      have : 2 * n < 2 * (j + 1) := by omega
      exact_mod_cast this
    have hpa := parity_eq_alpha (P.concat hadj) hAP (by rw [hlen, hdA])
    rw [hlen] at hpa
    have hvf : v ≠ .f := by
      rintro rfl; rw [distA_f] at hdA
      have : (0 : ℕ) = j + 1 := by exact_mod_cast hdA
      omega
    refine ⟨hb, hdA, hpa.symm, fun _ => ?_, fun h => absurd h hvf, Or.inl hpA⟩
    refine ⟨P, hadj, (isAltPath_iff_AP _).2 hAP, ?_, ?_⟩
    · rw [hlen, hpa]
    · rw [hlen, hdA]
section discNew
variable {v p : ExtV V} {k : ℕ}
abbrev S1 (s : St V) (v p : ExtV V) (k : ℕ) : St V :=
  discover { s with Q := s.Q.erase (s.cur, Ent.disc v p k) } v p k
theorem S1_A (u : ExtV V) : (S1 s v p k).A u = Function.update s.A v (k : ℕ∞) u := rfl
theorem S1_D (θ : Parity) (u : ExtV V) :
    (S1 s v p k).D θ u = if θ = parityOf k ∧ u = v then (k : ℕ∞) else s.D θ u := rfl
theorem S1_par (u : ExtV V) : (S1 s v p k).par u = Function.update s.par v p u := rfl
theorem S1_top : (S1 s v p k).top = s.top := rfl
theorem S1_Q : (S1 s v p k).Q = s.Q.erase (s.cur, Ent.disc v p k) := rfl
theorem S1_cur : (S1 s v p k).cur = s.cur := rfl
theorem S1_ins : (S1 s v p k).ins = s.ins := rfl
theorem S1_walk : (S1 s v p k).walk = s.walk := rfl
theorem S1_A_ne {u : ExtV V} (h : u ≠ v) : (S1 s v p k).A u = s.A u := by
  rw [S1_A, Function.update_of_ne h]
theorem S1_A_self : (S1 s v p k).A v = (k : ℕ∞) := by
  rw [S1_A, Function.update_self]
theorem S1_A_ne_top {u : ExtV V} (h : s.A u ≠ ⊤) : (S1 s v p k).A u ≠ ⊤ := by
  by_cases hu : u = v
  · subst hu; rw [S1_A_self]; exact ENat.natCast_ne_top k
  · rw [S1_A_ne hu]; exact h
theorem S1_par_ne {u : ExtV V} (h : u ≠ v) : (S1 s v p k).par u = s.par u := by
  rw [S1_par, Function.update_of_ne h]
theorem S1_D_ne {θ : Parity} {u : ExtV V} (h : u ≠ v) : (S1 s v p k).D θ u = s.D θ u := by
  rw [S1_D, if_neg (fun h' => h h'.2)]
theorem S1_D_old (hI : Inv G M s) (hA : s.A v = ⊤) {θ : Parity} {u : ExtV V}
    (h : s.D θ u ≠ ⊤) : (S1 s v p k).D θ u = s.D θ u := by
  have : u ≠ v := by rintro rfl; exact h (hI.undisc _ _ hA)
  exact S1_D_ne this
theorem S1_D_other (hI : Inv G M s) (hA : s.A v = ⊤) {θ : Parity} (h : θ ≠ parityOf k) :
    (S1 s v p k).D θ v = ⊤ := by
  rw [S1_D, if_neg (fun h' => h h'.1)]; exact hI.undisc _ _ hA
theorem S1_decided_iff (hI : Inv G M s) (hA : s.A v = ⊤) (u : ExtV V) :
    Decided (S1 s v p k) u ↔ Decided s u := by
  by_cases hu : u = v
  · subst hu
    have h1 : ¬ Decided s u := fun h => decided_A hI h hA
    refine ⟨fun h => absurd ?_ h, fun h => absurd h h1⟩
    unfold ubeta
    rw [S1_A_self]
    apply S1_D_other hI hA
    exact (parity_ne_flip _).symm
  · unfold Decided ubeta
    rw [S1_A_ne hu, S1_D_ne hu]
theorem inv_discNew (hmp : 2 * Fintype.card (ExtV V) + 2 ≤ mp) (hI : Inv G M s)
    (hw : s.walk = none) (hq : (s.cur, Ent.disc v p k) ∈ s.Q) (hA : s.A v = ⊤) :
    Inv G M (notify G M mp (S1 s v p k) v (parityOf k)) := by
  obtain ⟨hcur, hdA, halpha, hcand, hpf, hpA⟩ := disc_facts hI hq hA
  have hdec := S1_decided_iff (p := p) (k := k) hI hA
  have hDv : (S1 s v p k).D (parityOf k) v = (k : ℕ∞) := by
    rw [S1_D, if_pos ⟨rfl, rfl⟩]
  have hsnd : ∀ θ u, (S1 s v p k).D θ u ≠ ⊤ → (S1 s v p k).D θ u = dist G M θ u := by
    intro θ u h
    by_cases hc : θ = parityOf k ∧ u = v
    · obtain ⟨rfl, rfl⟩ := hc
      rw [hDv, ← halpha, dist_alpha, hdA]
    · rw [S1_D, if_neg hc] at h ⊢; exact hI.snd θ u h
  have hvf_of : v = .f → p = .f := hpf
  have hvA : (S1 s v p k).A v ≠ ⊤ := by rw [S1_A_self]; exact ENat.natCast_ne_top k
  have hne_e0 : ∀ v' p' k', v' ≠ v →
      ((2 * k' : ℕ), Ent.disc v' p' k') ≠ (s.cur, Ent.disc v p k) := by
    intro v' p' k' hv' he
    simp only [Prod.mk.injEq, Ent.disc.injEq] at he
    exact hv' he.2.1
  refine inv_notify (s := S1 s v p k) (v := v) (θ := parityOf k) (r := k) hmp hsnd
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hvA hDv (by rw [S1_cur, hcur]; omega) ?_
  · 
    intro u h
    by_cases hu : u = v
    · subst hu; rw [S1_A_self, hdA]
    · rw [S1_A_ne hu] at h ⊢; exact hI.aeq u h
  · 
    intro u h
    by_cases hu : u = v
    · subst hu; rw [S1_A_self]; exact hDv
    · rw [S1_A_ne hu] at h ⊢; rw [S1_D_ne hu]; exact hI.dalpha u h
  · 
    intro u θ h
    have hu : u ≠ v := by rintro rfl; rw [S1_A_self] at h; exact ENat.natCast_ne_top k h
    rw [S1_A_ne hu] at h; rw [S1_D_ne hu]; exact hI.undisc u θ h
  · 
    intro u h hf
    by_cases hu : u = v
    · subst hu; rw [S1_par, Function.update_self]; exact hcand hf
    · rw [S1_A_ne hu] at h; rw [S1_par_ne hu]; exact hI.parC u h hf
  · 
    intro u h
    by_cases hu : u = v
    · subst hu; rw [S1_par, Function.update_self]
      rcases hpA with h' | rfl
      · exact S1_A_ne_top h'
      · exact hvA
    · rw [S1_A_ne hu] at h; rw [S1_par_ne hu]; exact S1_A_ne_top (hI.parD u h)
  · 
    by_cases hf : (ExtV.f : ExtV V) = v
    · rw [S1_par, ← hf, Function.update_self]; exact hpf hf.symm
    · rw [S1_par_ne hf]; exact hI.parf
  · 
    intro u h; rw [S1_cur] at h; exact S1_A_ne_top (hI.compA u h)
  · 
    intro u h; rw [S1_cur] at h; exact (hdec u).2 (hI.compB u h)
  · 
    intro u h
    have h' := (hdec u).1 h
    have hu : u ≠ v := by rintro rfl; exact decided_A hI h' hA
    rw [S1_top, S1_par_ne hu]; exact hI.topD u h'
  · 
    intro u h; rw [S1_top]; exact hI.topU u (fun h' => h ((hdec u).2 h'))
  · 
    intro u h; rw [S1_top] at h; exact hI.topT u ((hdec _).1 h)
  · 
    intro b v' p' k' h
    rw [S1_Q] at h
    obtain ⟨hb, hc⟩ := hI.qd b v' p' k' (Multiset.mem_of_mem_erase h)
    refine ⟨hb, hc.imp id ?_⟩
    rintro ⟨j, hj, hadj, hD⟩
    exact ⟨j, hj, hadj, by rw [S1_D_old hI hA (by rw [hD]; exact ENat.natCast_ne_top j)]; exact hD⟩
  · 
    intro v' p' j hA' hadj hD
    by_cases hc : p' = v ∧ rho G M s(p', v') = parityOf k
    · left; exact hc
    · right
      have hv' : v' ≠ v := by rintro rfl; exact hvA hA'
      rw [S1_A_ne hv'] at hA'
      have hD' : s.D (rho G M s(p', v')) p' = j := by
        rw [S1_D, if_neg (fun h => hc ⟨h.2, h.1⟩)] at hD; exact hD
      rw [S1_Q, Multiset.mem_erase_of_ne (hne_e0 _ _ _ hv')]
      exact hI.qdc v' p' j hA' hadj hD'
  · 
    intro h
    have hv' : (ExtV.f : ExtV V) ≠ v := by rintro hf; subst hf; exact hvA h
    rw [S1_A_ne hv'] at h
    rw [S1_Q, Multiset.mem_erase_of_ne (by simpa using hne_e0 .f .f 0 hv')]
    exact hI.qdf h
  · 
    intro b y z h
    rw [S1_Q] at h
    obtain ⟨⟨hadj, hy, hz, h1, h2⟩, hv⟩ := hI.qe b y z (Multiset.mem_of_mem_erase h)
    have hyv : y ≠ v := by rintro rfl; exact hy hA
    have hzv : z ≠ v := by rintro rfl; exact hz hA
    refine ⟨⟨hadj, S1_A_ne_top hy, S1_A_ne_top hz, ?_, ?_⟩, hv⟩
    · rw [S1_par_ne hyv]; exact h1
    · rw [S1_par_ne hzv]; exact h2
  · 
    intro y z hadj hy hz hDy hDz h1 h2
    by_cases hyv : y = v
    · subst hyv
      by_cases hr : rho G M s(y, z) = parityOf k
      · right; left; exact ⟨rfl, hr⟩
      · exact absurd (S1_D_other hI hA hr) hDy
    by_cases hzv : z = v
    · subst hzv
      by_cases hr : rho G M s(y, z) = parityOf k
      · right; right; exact ⟨rfl, hr⟩
      · exact absurd (S1_D_other hI hA hr) hDz
    left
    rw [S1_A_ne hyv] at hy; rw [S1_A_ne hzv] at hz
    rw [S1_D_ne hyv] at hDy; rw [S1_D_ne hzv] at hDz
    rw [S1_par_ne hyv] at h1; rw [S1_par_ne hzv] at h2
    exact hI.ins y z hadj hy hz hDy hDz h1 h2
  · 
    intro y z h
    rw [S1_ins] at h
    rw [S1_walk, S1_top]
    rcases hI.proc y z h with ⟨b, hb⟩ | h | h
    · left
      refine ⟨b, hb.imp ?_ ?_⟩ <;> intro h' <;> rw [S1_Q, Multiset.mem_erase_of_ne (by simp)] <;>
        exact h'
    · right; left; exact h
    · right; right; exact h
  · 
    intro x0 y0 w h
    rw [S1_walk, hw] at h; cases h
  · 
    intro x hc
    obtain ⟨hadj, hrho, hxA, hxD, -, -, -, -⟩ := hc
    have hvol := vol_eq hsnd (by rw [hDv]; exact ENat.natCast_ne_top k) hxD hrho
    have h3 := l319_3b (G := G) (M := M) hadj.symm (by rw [← rho_symm, hrho, halpha])
    rw [vlevelE_symm, hvol, hdA] at h3
    rw [S1_cur, hcur]
    have : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (vol (S1 s v p k) (parityOf k) v x : ℕ∞) := by
      push_cast; exact h3
    have := (Nat.cast_le (α := ℕ∞)).1 this
    omega
end discNew
theorem inv_discOld (hI : Inv G M s) {v p : ExtV V} {k : ℕ}
    (hA : s.A v ≠ ⊤) :
    Inv G M { s with Q := s.Q.erase (s.cur, Ent.disc v p k) } := by
  have hne : ∀ v' p' k' b, v' ≠ v → (b, Ent.disc v' p' k') ≠ (s.cur, Ent.disc v p k) := by
    intro v' p' k' b hv' he
    simp only [Prod.mk.injEq, Ent.disc.injEq] at he
    exact hv' he.2.1
  refine
    { snd := hI.snd
      aeq := hI.aeq
      dalpha := hI.dalpha
      undisc := hI.undisc
      parC := hI.parC
      parD := hI.parD
      parf := hI.parf
      compA := hI.compA
      compB := hI.compB
      topD := hI.topD
      topU := hI.topU
      topT := hI.topT
      qd := fun b v' p' k' h => hI.qd b v' p' k' (Multiset.mem_of_mem_erase h)
      qdc := ?_
      qdf := ?_
      qe := fun b y z h => hI.qe b y z (Multiset.mem_of_mem_erase h)
      ins := hI.ins
      proc := ?_
      walk := hI.walk }
  · intro v' p' j hA' hadj hD
    have hv' : v' ≠ v := by rintro rfl; exact hA hA'
    show _ ∈ s.Q.erase _
    rw [Multiset.mem_erase_of_ne (hne _ _ _ _ hv')]
    exact hI.qdc v' p' j hA' hadj hD
  · intro h
    have hv' : (ExtV.f : ExtV V) ≠ v := by rintro hf; rw [← hf] at hA; exact hA h
    show _ ∈ s.Q.erase _
    rw [Multiset.mem_erase_of_ne (hne _ _ _ _ hv')]
    exact hI.qdf h
  · intro y z h
    rcases hI.proc y z h with ⟨b, hb⟩ | h | h
    · left
      refine ⟨b, hb.imp ?_ ?_⟩ <;> intro h' <;> show _ ∈ s.Q.erase _ <;>
        rw [Multiset.mem_erase_of_ne (by simp)] <;> exact h'
    · right; left; exact h
    · right; right; exact h
end ForgetAlt.FA.CDM
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ForgetAlt.FA.CDM
open ForgetAlt ForgetAlt.IKYA ForgetAlt.FA.ACD SimpleGraph BergeMatching.Core
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph}
variable {s : St V}
theorem disc_complete (hI : Inv G M s) (hQ : ∀ e, (s.cur, e) ∉ s.Q) {v : ExtV V} {k : ℕ}
    (hv : distA G M v = k) (hc : 2 * k = s.cur) : s.A v ≠ ⊤ := by
  intro hA
  rcases k with _ | j
  · have hf := eq_f_of_distA_zero (by rw [hv]; rfl)
    subst hf
    have := hI.qdf hA
    rw [← hc] at hQ
    exact hQ _ this
  · have hreach : Reach G M v := by unfold Reach; rw [hv]; exact ENat.natCast_lt_top _
    have hvf : v ≠ .f := by
      rintro rfl; rw [distA_f] at hv
      have : (0 : ℕ) = j + 1 := by exact_mod_cast hv
      omega
    obtain ⟨p, hp⟩ := candParents_nonempty hreach hvf
    obtain ⟨q, hadj, -⟩ := id hp
    obtain ⟨hrho, hdp⟩ := (candParents_iff hreach hadj).1 hp
    rw [hv, ← hrho] at hdp
    have hdj : dist G M (rho G M s(p, v)) p = j := by
      have hfin : dist G M (rho G M s(p, v)) p ≠ ⊤ := fun h => by
        rw [h, top_add] at hdp
        exact ENat.natCast_ne_top (j + 1) (by rw [← hdp]; try push_cast)
      obtain ⟨m, hm⟩ := exists_nat_of_ne_top hfin
      rw [hm] at hdp ⊢
      have : m + 1 = j + 1 := by exact_mod_cast hdp
      have : m = j := by omega
      rw [this]
    have hpreach : Reach G M p := reach_of_dist (by rw [hdj]; exact ENat.natCast_ne_top j)
    have hDp : s.D (rho G M s(p, v)) p = j := by
      rcases parity_cases (G := G) (M := M) (rho G M s(p, v)) p with h | h
      · rw [h, dist_alpha] at hdj
        have hpA : s.A p ≠ ⊤ := hI.compA p (by
          rw [hdj, ← hc]
          have : 2 * j < 2 * (j + 1) := by omega
          exact_mod_cast this)
        rw [h, D_alpha hI hpA, hdj]
      · rw [h, dist_beta] at hdj
        have hlt := distA_lt_distB hpreach
        rw [hdj] at hlt
        obtain ⟨a, ha⟩ := exists_nat_of_ne_top (ne_top_of_lt hlt)
        rw [ha] at hlt
        have hlt' : a < j := by exact_mod_cast hlt
        have hdec : Decided s p := hI.compB p (by
          rw [vlevelV_def, ha, hdj, ← hc]
          have : a + j < 2 * (j + 1) := by omega
          exact_mod_cast this)
        rw [h, D_beta hI hdec, hdj]
    have := hI.qdc v p j hA hadj hDp
    rw [hc] at this
    exact hQ _ this
theorem edge_complete (hM : M.IsMatching) (hI : Inv G M s) (hw : s.walk = none)
    (hQ : ∀ e, (s.cur, e) ∉ s.Q) :
    ∀ n : ℕ, ∀ v, distB G M v = n → vlevelV G M v = s.cur → Decided s v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hBn hvc
  set T := ext (G := G) (M := M) s.A s.par with hTdef
  have hT : IsABT G M T := ext_ABT hI
  have hreach : Reach G M v := reach_of_dist (θ := beta G M v)
    (by rw [dist_beta, hBn]; exact ENat.natCast_ne_top n)
  have h38 := (lemma_3_8 G M hM T hT).1 v hreach
  have hex : ∃ e, IsIncoming G M T v e := by
    by_contra hne
    push Not at hne
    have : vlevelV G M v = ⊤ := by
      rw [h38]; simp [hne]
    rw [hvc] at this; exact ENat.natCast_ne_top _ this
  have hmie := mieOf_spec (G := G) (M := M) T v hex
  obtain ⟨-, hM2, -, -, hM4⟩ := lemma_3_6 G M hM T hT (mieOf (G := G) (M := M) T)
    (mieOf_spec T) v (by rw [hBn]; exact ENat.natCast_lt_top n)
  set e := mieOf (G := G) (M := M) T v with hedef
  have hinc := hmie.1
  have hve : vlevelE G M e = s.cur :=
    le_antisymm (hM2.trans hvc.le) (by rw [← hvc, h38]; exact iInf₂_le e hinc)
  obtain ⟨hes, hnt, y, z, heq, hny, hz⟩ := hinc
  rw [heq] at hve hM4 hnt
  have hadj : (extGraph G M).Adj y z := by rw [heq] at hes; exact hes
  have hodd := vlevelE_odd hve
  set k := s.cur / 2 with hk
  have hck : s.cur = 2 * k + 1 := by omega
  have hve' : vlevelE G M s(y, z) = ((2 * k + 1 : ℕ) : ℕ∞) := by rw [hve, hck]
  have hyA : s.A y ≠ ⊤ := hI.compA y (by
    have := l319_2 hadj hve'
    obtain ⟨a, ha⟩ := exists_nat_of_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) this)
    rw [ha] at this ⊢; rw [hck]
    have : a ≤ k := by exact_mod_cast this
    have : 2 * a < 2 * k + 1 := by omega
    exact_mod_cast this)
  have hzA : s.A z ≠ ⊤ := hI.compA z (by
    have := l319_2 hadj.symm (by rw [vlevelE_symm]; exact hve')
    obtain ⟨a, ha⟩ := exists_nat_of_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) this)
    rw [ha] at this ⊢; rw [hck]
    have : a ≤ k := by exact_mod_cast this
    have : 2 * a < 2 * k + 1 := by omega
    exact_mod_cast this)
  have hknown : ∀ x x', (extGraph G M).Adj x' x → vlevelE G M s(x', x) = s.cur →
      dist G M (rho G M s(x', x)) x < n → s.A x ≠ ⊤ → s.D (rho G M s(x', x)) x ≠ ⊤ := by
    intro x x' hadj' hv' hlt hxA
    rcases parity_cases (G := G) (M := M) (rho G M s(x', x)) x with h | h
    · rw [h, D_alpha hI hxA]; exact hI.aeq x hxA ▸ hxA
    · have h3a := l319_3a hadj' h
      rw [hv'] at h3a
      have hdec : Decided s x := by
        rcases lt_or_eq_of_le h3a with h' | h'
        · exact hI.compB x h'
        · rw [h, dist_beta] at hlt
          obtain ⟨m, hm⟩ := exists_nat_of_ne_top (ne_top_of_lt hlt)
          rw [hm] at hlt
          exact ih m (by exact_mod_cast hlt) x hm h'
      rw [h]; exact (decided_iff hI hxA).1 hdec
  have hhl : hlevelE G M s(y, z) < n := by rw [← hBn]; exact hM4
  rw [hlevelE_mk] at hhl
  have hDy : s.D (rho G M s(y, z)) y ≠ ⊤ := by
    rw [rho_symm]
    refine hknown y z hadj.symm (by rw [vlevelE_symm]; exact hve) ?_ hyA
    rw [← rho_symm]; exact lt_of_le_of_lt (le_max_left _ _) hhl
  have hDz : s.D (rho G M s(y, z)) z ≠ ⊤ :=
    hknown z y hadj hve (lt_of_le_of_lt (le_max_right _ _) hhl) hzA
  have hpy : s.par y ≠ z := by
    intro h
    by_cases hyf : y = .f
    · subst hyf; rw [hI.parf] at h; exact hadj.ne h
    · exact hnt ⟨y, hyf, reach_of_A hI hyA, by rw [hTdef, ext_of_ne hyA, h]⟩
  have hpz : s.par z ≠ y := by
    intro h
    by_cases hzf : z = .f
    · subst hzf; rw [hI.parf] at h; exact hadj.ne h.symm
    · exact hnt ⟨z, hzf, reach_of_A hI hzA, by rw [hTdef, ext_of_ne hzA, h, Sym2.eq_swap]⟩
  have hins := hI.ins y z hadj hyA hzA hDy hDz hpy hpz
  have htop : s.top y = s.top z := by
    rcases hI.proc y z hins with ⟨b, hb | hb⟩ | ⟨w, hw' | hw'⟩ | h
    · obtain ⟨-, hvb⟩ := hI.qe _ _ _ hb
      rw [hve] at hvb
      have : s.cur = b := by exact_mod_cast hvb
      rw [this] at hQ; exact absurd hb (hQ _)
    · obtain ⟨-, hvb⟩ := hI.qe _ _ _ hb
      rw [vlevelE_symm, hve] at hvb
      have : s.cur = b := by exact_mod_cast hvb
      rw [this] at hQ; exact absurd hb (hQ _)
    · rw [hw] at hw'; cases hw'
    · rw [hw] at hw'; cases hw'
    · exact h
  obtain ⟨i, hi⟩ := (inSubtree_iff hI hzA).1 hz
  have hny' := fun h => hny ((inSubtree_iff hI hyA).2 h)
  obtain ⟨J, hJ1, hJ2⟩ := top_chain hI z
  by_cases hiJ : i < J
  · have := hJ2 i hiJ; rwa [hi] at this
  · exfalso
    obtain ⟨J', hJ'⟩ := top_anc hI y
    apply hny'
    refine ⟨(i - J) + J', ?_⟩
    rw [Function.iterate_add_apply, hJ', htop, ← hJ1, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (not_lt.1 hiJ), hi]
theorem inv_advance (hM : M.IsMatching) (hI : Inv G M s) (hw : s.walk = none)
    (hQ : ∀ e, (s.cur, e) ∉ s.Q) : Inv G M { s with cur := s.cur + 1 } := by
  refine
    { snd := hI.snd
      aeq := hI.aeq
      dalpha := hI.dalpha
      undisc := hI.undisc
      parC := hI.parC
      parD := hI.parD
      parf := hI.parf
      compA := ?_
      compB := ?_
      topD := hI.topD
      topU := hI.topU
      topT := hI.topT
      qd := hI.qd
      qdc := hI.qdc
      qdf := hI.qdf
      qe := hI.qe
      ins := hI.ins
      proc := hI.proc
      walk := fun x0 y0 w h => by
        change s.walk = _ at h; rw [hw] at h; cases h }
  · intro v h
    change 2 * distA G M v < ((s.cur + 1 : ℕ) : ℕ∞) at h
    by_cases h' : 2 * distA G M v < s.cur
    · exact hI.compA v h'
    · have hfin : distA G M v ≠ ⊤ := by
        intro ht; rw [ht] at h; simp at h
      obtain ⟨k, hk⟩ := exists_nat_of_ne_top hfin
      rw [hk] at h h'
      have h1 : 2 * k < s.cur + 1 := by exact_mod_cast h
      have h2 : ¬ 2 * k < s.cur := by exact_mod_cast h'
      exact disc_complete hI hQ hk (by omega)
  · intro v h
    change vlevelV G M v < ((s.cur + 1 : ℕ) : ℕ∞) at h
    show Decided s v
    by_cases h' : vlevelV G M v < s.cur
    · exact hI.compB v h'
    · have hfin : vlevelV G M v ≠ ⊤ := by
        intro ht; rw [ht] at h; simp at h
      obtain ⟨c, hc⟩ := exists_nat_of_ne_top hfin
      rw [hc] at h h'
      have h1 : c < s.cur + 1 := by exact_mod_cast h
      have h2 : ¬ c < s.cur := by exact_mod_cast h'
      have hcc : c = s.cur := by omega
      have hB : distB G M v ≠ ⊤ := by
        intro ht; rw [vlevelV_def, ht] at hc; simp at hc
      obtain ⟨n, hn⟩ := exists_nat_of_ne_top hB
      exact edge_complete hM hI hw hQ n v hn (by rw [hc, hcc])
end ForgetAlt.FA.CDM
end


