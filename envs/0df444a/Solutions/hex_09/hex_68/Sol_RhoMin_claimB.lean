-- Prove2me | solution 1 for RhoMin.claimB
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T11:16:38.753995+00:00
-- url     : https://prove2.me/submissions/5a7e438e-9e79-47ce-a078-210b43ed7018

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card

namespace RhoMin

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n)

/-- One step towards t along the P-line (positions). -/
def pstep (v : Fin n) : Fin n :=
  if h : v.val < t.val then ⟨v.val + 1, by have := t.isLt; omega⟩
  else ⟨v.val - 1, by have := v.isLt; omega⟩

/-- One step towards t along the V-line (values). -/
def vstep (v : Fin n) : Fin n :=
  σ.symm (if h : (σ v).val < (σ t).val then ⟨(σ v).val + 1, by have := (σ t).isLt; omega⟩
    else ⟨(σ v).val - 1, by have := (σ v).isLt; omega⟩)

/-- The parent of a copy: one step towards t on its line (t itself is the copy `(t, true)`). -/
def rpar (x : Fin n × Bool) : Fin n × Bool :=
  if x.2 then (vstep σ t x.1, true)
  else if pstep t x.1 = t then (t, true) else (pstep t x.1, false)

/-- Distance to t along the line of the copy. -/
def dst (x : Fin n × Bool) : ℕ :=
  if x.2 then ((σ x.1).val - (σ t).val) + ((σ t).val - (σ x.1).val)
  else (x.1.val - t.val) + (t.val - x.1.val)

theorem pstep_val (v : Fin n) :
    (pstep t v).val = if v.val < t.val then v.val + 1 else v.val - 1 := by
  unfold pstep; split_ifs <;> rfl

theorem vstep_val (v : Fin n) :
    (σ (vstep σ t v)).val = if (σ v).val < (σ t).val then (σ v).val + 1 else (σ v).val - 1 := by
  unfold vstep; rw [Equiv.apply_symm_apply]; split_ifs <;> rfl

variable {t}

theorem ok_rpar (ht0 : t.val ≠ 0) (x : Fin n × Bool) (hx : Ok t x) : Ok t (rpar σ t x) := by
  rcases x with ⟨v, b⟩
  cases b
  · simp only [rpar, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · exact Or.inl rfl
    · rcases hx with hb | ⟨h0, hvt⟩
      · simp at hb
      refine Or.inr ⟨?_, h⟩
      have hv : v.val ≠ t.val := fun e => hvt (Fin.ext e)
      rw [pstep_val]; split_ifs <;> omega
  · exact Or.inl rfl

/-- The parent, on the vertex type of G^t. -/
def par (ht0 : t.val ≠ 0) (x : SV t) : SV t := ⟨rpar σ t x.1, ok_rpar σ ht0 x.1 x.2⟩

/-- The vertex t of G^t. -/
def tv (t : Fin n) : SV t := ⟨(t, true), Or.inl rfl⟩

theorem ne_tv_iff {x : SV t} : x ≠ tv t ↔ x.1 ≠ (t, true) := by
  constructor
  · intro h e; exact h (Subtype.ext e)
  · intro h e; exact h (by rw [e]; rfl)

/-- A copy other than t is not at position t. -/
theorem pos_ne_of_ne_tv {x : SV t} (h : x ≠ tv t) : x.1.1 ≠ t := by
  rcases x with ⟨⟨v, b⟩, hok⟩
  intro hv; simp only at hv; subst hv
  rcases hok with hb | ⟨_, hne⟩
  · simp only at hb; subst hb; exact h rfl
  · exact hne rfl

theorem par_adj (ht0 : t.val ≠ 0) (x : SV t) (hx : x ≠ tv t) : (Gt σ t).Adj x (par σ ht0 x) := by
  have hxt := pos_ne_of_ne_tv hx
  rcases x with ⟨⟨v, b⟩, hok⟩
  simp only at hxt
  have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
  change GAdj σ t (v, b) (rpar σ t (v, b))
  cases b
  · simp only [rpar, Bool.false_eq_true, ↓reduceIte]
    have hp : PAdj v (pstep t v) := by
      unfold PAdj; rw [pstep_val]; split_ifs <;> omega
    split_ifs with h
    · exact Or.inr (Or.inr ⟨h ▸ hp, Or.inl rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨hp, Or.inl rfl, Or.inl rfl⟩)
  · simp only [rpar, ↓reduceIte]
    have hσ : (σ v).val ≠ (σ t).val := fun e => hxt (σ.injective (Fin.ext e))
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    show (σ v).val + 1 = (σ (vstep σ t v)).val ∨ (σ (vstep σ t v)).val + 1 = (σ v).val
    rw [vstep_val]; split_ifs <;> omega

theorem par_dst (ht0 : t.val ≠ 0) (x : SV t) (hx : x ≠ tv t) :
    dst σ t (par σ ht0 x).1 < dst σ t x.1 := by
  have hxt := pos_ne_of_ne_tv hx
  rcases x with ⟨⟨v, b⟩, hok⟩
  simp only at hxt
  have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
  simp only [par]
  cases b
  · simp only [rpar, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [dst, ↓reduceIte, Bool.false_eq_true]; omega
    · simp only [dst, Bool.false_eq_true, ↓reduceIte]; rw [pstep_val]; split_ifs <;> omega
  · have hσ : (σ v).val ≠ (σ t).val := fun e => hxt (σ.injective (Fin.ext e))
    simp only [rpar, dst, ↓reduceIte]; rw [vstep_val]; split_ifs <;> omega

theorem par_flag_true (ht0 : t.val ≠ 0) (x : SV t) (h : x.1.2 = true) :
    (par σ ht0 x).1.2 = true := by
  simp [par, rpar, h]

theorem par_flag_false (ht0 : t.val ≠ 0) (x : SV t) (h : x.1.2 = false) :
    (par σ ht0 x).1.2 = false ∨ par σ ht0 x = tv t := by
  simp only [par, rpar, h, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · right; rfl
  · left; rfl

theorem par_inj (ht0 : t.val ≠ 0) (x y : SV t) (hx : x ≠ tv t) (hy : y ≠ tv t)
    (hxy : par σ ht0 x = par σ ht0 y) (hp : par σ ht0 x ≠ tv t) : x = y := by
  have hxt := pos_ne_of_ne_tv hx
  have hyt := pos_ne_of_ne_tv hy
  rw [ne_tv_iff] at hp
  have hxy' : rpar σ t x.1 = rpar σ t y.1 := congrArg Subtype.val hxy
  simp only [par] at hp
  rcases x with ⟨⟨v, b⟩, hokx⟩
  rcases y with ⟨⟨w, c⟩, hoky⟩
  simp only at hxt hyt hxy' hp
  have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
  have hw : w.val ≠ t.val := fun e => hyt (Fin.ext e)
  apply Subtype.ext
  cases b <;> cases c <;> simp only [rpar, Bool.false_eq_true, ↓reduceIte] at hxy' hp
  · -- both P-copies
    split_ifs at hxy' hp with h1 h2 h2
    · exact absurd rfl hp
    · simp at hxy'
    · simp at hxy'
    · have e := congrArg (fun p : Fin n × Bool => p.1.val) hxy'
      simp only [pstep_val] at e
      have h1' : (pstep t v).val ≠ t.val := fun e' => h1 (Fin.ext e')
      rw [pstep_val] at h1'
      have hvw : v = w := Fin.ext (by split_ifs at e h1' <;> omega)
      subst hvw; rfl
  · split_ifs at hxy' hp with h
    · exact absurd rfl hp
    · simp at hxy'
  · split_ifs at hxy' with h
    · exact absurd (by simp_all) hp
    · simp at hxy'
  · -- both V-copies
    have e := congrArg (fun p : Fin n × Bool => (σ p.1).val) hxy'
    simp only [vstep_val] at e
    have hp' : (σ (vstep σ t v)).val ≠ (σ t).val := by
      intro e'; apply hp; rw [σ.injective (Fin.ext e')]
    rw [vstep_val] at hp'
    have hσv : (σ v).val ≠ (σ t).val := fun e => hxt (σ.injective (Fin.ext e))
    have hσw : (σ w).val ≠ (σ t).val := fun e => hyt (σ.injective (Fin.ext e))
    have hvw : v = w := σ.injective (Fin.ext (by split_ifs at e hp' <;> omega))
    subst hvw; rfl

/-- t has at most two children on each line. -/
theorem card_tchildren (ht0 : t.val ≠ 0) (s : Finset (SV t)) (b : Bool) :
    (s.filter (fun x => x.1.2 = b ∧ par σ ht0 x = tv t ∧ x ≠ tv t)).card ≤ 2 := by
  classical
  let f : SV t → ℕ := fun x => if b then (σ x.1.1).val else x.1.1.val
  let m : ℕ := if b then (σ t).val else t.val
  have hmaps : Set.MapsTo f ↑(s.filter (fun x => x.1.2 = b ∧ par σ ht0 x = tv t ∧ x ≠ tv t))
      ↑({m + 1, m - 1} : Finset ℕ) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨_, hb, hpar, hne⟩ := hx
    have hxt := pos_ne_of_ne_tv hne
    have e : rpar σ t x.1 = (t, true) := congrArg Subtype.val hpar
    rcases x with ⟨⟨v, c⟩, hok⟩
    simp only at hb hxt e; subst hb
    have hv : v.val ≠ t.val := fun e => hxt (Fin.ext e)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      f, m]
    cases c
    · simp only [rpar, Bool.false_eq_true, ↓reduceIte] at e ⊢
      split_ifs at e with h
      · have := congrArg Fin.val h; rw [pstep_val] at this; split_ifs at this <;> omega
      · simp at e
    · simp only [rpar, ↓reduceIte, Prod.mk.injEq, and_true] at e ⊢
      have := congrArg (fun z => (σ z).val) e; simp only [vstep_val] at this
      split_ifs at this <;> omega
  have hinj : Set.InjOn f ↑(s.filter (fun x => x.1.2 = b ∧ par σ ht0 x = tv t ∧ x ≠ tv t)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    apply Subtype.ext
    rcases x with ⟨⟨v, c⟩, _⟩
    rcases y with ⟨⟨w, d⟩, _⟩
    simp only at hx hy
    obtain ⟨_, hc, -⟩ := hx
    obtain ⟨_, hd, -⟩ := hy
    show (v, c) = (w, d)
    rw [hc, hd]
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hxy; rw [Fin.ext hxy]
    · simp only [f, ↓reduceIte] at hxy; rw [σ.injective (Fin.ext hxy)]
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans Finset.card_le_two
end RhoMin

namespace RhoMin

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- Reachability inside G − U, as a reflexive-transitive closure of surviving edges. -/
def RelOut (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop := G.Adj a b ∧ a ∉ U ∧ b ∉ U

theorem odd_le_of_reps (G : SimpleGraph V) (U R : Finset V)
    (h : ∀ x ∉ U, ∃ r ∈ R, r ∉ U ∧ Relation.ReflTransGen (RelOut G U) r x) :
    ((⊤ : G.Subgraph).deleteVerts ↑U).coe.oddComponents.ncard ≤ R.card := by
  set H := ((⊤ : G.Subgraph).deleteVerts ↑U).coe with hH
  have hv : ∀ a, a ∉ U → a ∈ ((⊤ : G.Subgraph).deleteVerts ↑U).verts := by
    intro a ha; simp [ha]
  have hreach : ∀ a (ha : a ∉ U) b, Relation.ReflTransGen (RelOut G U) a b →
      ∀ hb : b ∉ U, H.Reachable ⟨a, hv a ha⟩ ⟨b, hv b hb⟩ := by
    intro a ha b hab
    induction hab with
    | refl => intro _; exact Reachable.refl _
    | tail _ hcd ih =>
      intro hd
      obtain ⟨hadj, hc, _⟩ := hcd
      refine (ih hc).trans (Adj.reachable ?_)
      show ((⊤ : G.Subgraph).deleteVerts ↑U).Adj _ _
      exact Subgraph.deleteVerts_adj.2 ⟨trivial, hc, trivial, hd, hadj⟩
  have key : ∀ C : H.ConnectedComponent, ∃ r, r ∈ R ∧ ∃ hr : r ∉ U,
      C = H.connectedComponentMk ⟨r, hv r hr⟩ := by
    intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      obtain ⟨x, hx⟩ := x
      have hxU : x ∉ U := by simpa [Subgraph.deleteVerts_verts] using hx
      obtain ⟨r, hrR, hrU, hrx⟩ := h x hxU
      exact ⟨r, hrR, hrU, (ConnectedComponent.eq.2 (hreach r hrU x hrx hxU)).symm⟩
  choose f hfR hfU hf using key
  calc H.oddComponents.ncard ≤ (↑R : Set V).ncard := by
        refine Set.ncard_le_ncard_of_injOn f (fun C _ => hfR C) ?_
        intro C _ C' _ hCC
        rw [hf C, hf C']
        congr 1
        exact Subtype.ext hCC
    _ = R.card := Set.ncard_coe_finset R

theorem not_violator (G : SimpleGraph V) (U : Finset V) (heven : Even (Fintype.card V))
    (h : ((⊤ : G.Subgraph).deleteVerts ↑U).coe.oddComponents.ncard ≤ U.card + 1) :
    ¬ G.IsTutteViolator ↑U := by
  intro hv
  unfold IsTutteViolator at hv
  rw [Set.ncard_coe_finset] at hv
  have heq : ((⊤ : G.Subgraph).deleteVerts ↑U).coe.oddComponents.ncard = U.card + 1 := by omega
  have hpar := ((⊤ : G.Subgraph).deleteVerts ↑U).coe.odd_ncard_oddComponents
  rw [heq] at hpar
  have hcard : Nat.card ↥((⊤ : G.Subgraph).deleteVerts ↑U).verts = Fintype.card V - U.card := by
    rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
      ← Set.compl_eq_univ_sdiff]
    have := Set.ncard_add_ncard_compl (↑U : Set V)
    rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card] at this
    omega
  rw [hcard] at hpar
  have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
  rcases heven with ⟨m, hm⟩
  rcases Nat.even_or_odd U.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : Odd (U.card + 1) := ⟨k, by omega⟩
    obtain ⟨j, hj⟩ := hpar.1 this
    omega
  · have : ¬ Odd (U.card + 1) := by
      rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
    apply this; apply hpar.2
    exact ⟨m - k - 1, by omega⟩
end RhoMin

namespace RhoMin

open SimpleGraph

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : Fin n}

theorem walk_to_start (ht0 : t.val ≠ 0) (U : Finset (SV t)) :
    ∀ k (x : SV t), dst σ t x.1 = k → x ∉ U → ∃ r, r ∉ U ∧ (r = tv t ∨ par σ ht0 r ∈ U) ∧
      Relation.ReflTransGen (RelOut (Gt σ t) U) r x ∧ (tv t ∈ U → r.1.2 = x.1.2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk hxU
  by_cases hx : x = tv t
  · exact ⟨x, hxU, Or.inl hx, .refl, fun _ => rfl⟩
  by_cases hp : par σ ht0 x ∈ U
  · exact ⟨x, hxU, Or.inr hp, .refl, fun _ => rfl⟩
  obtain ⟨r, hrU, hr, hrel, hflag⟩ := ih _ (hk ▸ par_dst σ ht0 x hx) (par σ ht0 x) rfl hp
  refine ⟨r, hrU, hr, hrel.tail ⟨(par_adj σ ht0 x hx).symm, hp, hxU⟩, fun htU => ?_⟩
  rw [hflag htU]
  have hpt : par σ ht0 x ≠ tv t := fun e => hp (e ▸ htU)
  cases hb : x.1.2
  · rcases par_flag_false σ ht0 x hb with h | h
    · exact h
    · exact absurd h hpt
  · exact par_flag_true σ ht0 x hb

/-- The rung between the two copies of a position. -/
theorem rung_adj (x y : SV t) (hpos : x.1.1 = y.1.1) (hfl : x.1.2 ≠ y.1.2) : (Gt σ t).Adj x y :=
  Or.inl ⟨hpos, hfl⟩

theorem comps_le (ht0 : t.val ≠ 0) (U : Finset (SV t)) :
    ((⊤ : (Gt σ t).Subgraph).deleteVerts ↑U).coe.oddComponents.ncard ≤ U.card + 1 := by
  classical
  have walk := fun x hx => walk_to_start σ ht0 U _ x rfl hx
  set starts := Finset.univ.filter (fun r : SV t => r ∉ U ∧ (r = tv t ∨ par σ ht0 r ∈ U)) with hst
  have mem_starts : ∀ r, r ∈ starts ↔ r ∉ U ∧ (r = tv t ∨ par σ ht0 r ∈ U) := by
    intro r; simp [hst]
  by_cases htU : tv t ∈ U
  · ----- REACH Case 2: t ∈ U
    have hneU : ∀ x, x ∉ U → x ≠ tv t := fun x hx e => hx (e ▸ htU)
    have hparU : ∀ x ∈ starts, par σ ht0 x ∈ U := by
      intro x hx
      obtain ⟨hxU, h⟩ := (mem_starts x).1 hx
      rcases h with h | h
      · exact absurd h (hneU x hxU)
      · exact h
    set SP := starts.filter (fun r => r.1.2 = false) with hSP
    set SVs := starts.filter (fun r => r.1.2 = true) with hSVs
    set PU := U.filter (fun z : SV t => z.1.2 = false) with hPU
    set VU := (U.filter (fun z : SV t => z.1.2 = true)).erase (tv t) with hVU
    have hU : PU.card + VU.card + 1 ≤ U.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := U) (fun z : SV t => z.1.2 = false)
      have h2 : U.filter (fun z : SV t => ¬ z.1.2 = false) = U.filter (fun z : SV t => z.1.2 = true) := by
        ext z; simp
      have h3 : tv t ∈ U.filter (fun z : SV t => z.1.2 = true) := by
        simp only [Finset.mem_filter]; exact ⟨htU, rfl⟩
      have h4 := Finset.card_erase_of_mem h3
      have h5 : 0 < (U.filter (fun z : SV t => z.1.2 = true)).card := Finset.card_pos.2 ⟨_, h3⟩
      rw [h2] at h1; rw [hVU, hPU]; omega
    -- P-starts and V-starts
    have hSPc : SP.card ≤ PU.card + 2 := by
      have hsub : SP ⊆ SP.filter (fun x => x.1.2 = false ∧ par σ ht0 x = tv t ∧ x ≠ tv t) ∪
          SP.filter (fun x => par σ ht0 x ≠ tv t) := by
        intro x hx
        have hx' := hx
        rw [hSP, Finset.mem_filter] at hx'
        have hxne := hneU x ((mem_starts x).1 hx'.1).1
        by_cases h : par σ ht0 x = tv t
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hx'.2, h, hxne⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
      have h1 := card_tchildren σ ht0 SP false
      have h2 : (SP.filter (fun x => par σ ht0 x ≠ tv t)).card ≤ PU.card := by
        refine Finset.card_le_card_of_injOn (par σ ht0) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter, hSP, Finset.mem_filter] at hx
          rw [Finset.mem_coe, hPU, Finset.mem_filter]
          refine ⟨hparU x hx.1.1, ?_⟩
          rcases par_flag_false σ ht0 x hx.1.2 with h | h
          · exact h
          · exact absurd h hx.2
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, hSP, Finset.mem_filter] at hx hy
          exact par_inj σ ht0 x y (hneU x ((mem_starts x).1 hx.1.1).1)
            (hneU y ((mem_starts y).1 hy.1.1).1) hxy hx.2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hSVc : SVs.card ≤ VU.card + 2 := by
      have hsub : SVs ⊆ SVs.filter (fun x => x.1.2 = true ∧ par σ ht0 x = tv t ∧ x ≠ tv t) ∪
          SVs.filter (fun x => par σ ht0 x ≠ tv t) := by
        intro x hx
        have hx' := hx
        rw [hSVs, Finset.mem_filter] at hx'
        have hxne := hneU x ((mem_starts x).1 hx'.1).1
        by_cases h : par σ ht0 x = tv t
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hx'.2, h, hxne⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
      have h1 := card_tchildren σ ht0 SVs true
      have h2 : (SVs.filter (fun x => par σ ht0 x ≠ tv t)).card ≤ VU.card := by
        refine Finset.card_le_card_of_injOn (par σ ht0) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter, hSVs, Finset.mem_filter] at hx
          rw [Finset.mem_coe, hVU, Finset.mem_erase, Finset.mem_filter]
          exact ⟨hx.2, hparU x hx.1.1, par_flag_true σ ht0 x hx.1.2⟩
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter, hSVs, Finset.mem_filter] at hx hy
          exact par_inj σ ht0 x y (hneU x ((mem_starts x).1 hx.1.1).1)
            (hneU y ((mem_starts y).1 hy.1.1).1) hxy hx.2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    -- the "dead" starts
    set YA := SVs.filter (fun r => r.1.1.val = 0 ∨ ∃ z ∈ U, z.1 = (r.1.1, false)) with hYA
    set XB := SP.filter (fun r => ∃ z ∈ U, z.1 = (r.1.1, true)) with hXB
    let o : Fin n := ⟨0, by have := t.isLt; omega⟩
    have hYAc : YA.card ≤ PU.card + 1 := by
      have h1 : YA.card ≤ (insert o (PU.image (fun z => z.1.1))).card := by
        refine Finset.card_le_card_of_injOn (fun r : SV t => r.1.1) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, hYA, Finset.mem_filter] at hr
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
          rcases hr.2 with h | ⟨z, hzU, hz⟩
          · exact Or.inl (Fin.ext h)
          · refine Or.inr ⟨z, ?_, by rw [hz]⟩
            rw [hPU, Finset.mem_filter]; exact ⟨hzU, by rw [hz]⟩
        · intro r hr r' hr' h
          rw [Finset.mem_coe, hYA, Finset.mem_filter, hSVs, Finset.mem_filter] at hr hr'
          exact Subtype.ext (Prod.ext h (hr.1.2.trans hr'.1.2.symm))
      exact h1.trans ((Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := PU) (f := fun z : SV t => z.1.1); omega))
    have hXBc : XB.card ≤ VU.card := by
      have h1 : XB.card ≤ (VU.image (fun z => z.1.1)).card := by
        refine Finset.card_le_card_of_injOn (fun r : SV t => r.1.1) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, hXB, Finset.mem_filter, hSP, Finset.mem_filter] at hr
          obtain ⟨⟨hrs, _⟩, z, hzU, hz⟩ := hr
          have hrt := pos_ne_of_ne_tv (hneU r ((mem_starts r).1 hrs).1)
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨z, ?_, by rw [hz]⟩
          rw [hVU, Finset.mem_erase, Finset.mem_filter]
          refine ⟨?_, hzU, by rw [hz]⟩
          intro e; apply hrt
          have := congrArg (fun x : SV t => x.1.1) e
          simp only [hz] at this; simpa [tv] using this
        · intro r hr r' hr' h
          rw [Finset.mem_coe, hXB, Finset.mem_filter, hSP, Finset.mem_filter] at hr hr'
          exact Subtype.ext (Prod.ext h (hr.1.2.trans hr'.1.2.symm))
      exact h1.trans Finset.card_image_le
    -- R_A covers
    have hA := odd_le_of_reps (Gt σ t) U (SP ∪ YA) (by
      intro x hx
      obtain ⟨r, hrU, hr, hrel, hfl⟩ := walk x hx
      have hrs : r ∈ starts := (mem_starts r).2 ⟨hrU, hr⟩
      cases hxb : x.1.2
      · refine ⟨r, Finset.mem_union_left _ ?_, hrU, hrel⟩
        rw [hSP, Finset.mem_filter]; exact ⟨hrs, (hfl htU).trans hxb⟩
      · have hrb : r.1.2 = true := (hfl htU).trans hxb
        by_cases hd : r.1.1.val = 0 ∨ ∃ z ∈ U, z.1 = (r.1.1, false)
        · refine ⟨r, Finset.mem_union_right _ ?_, hrU, hrel⟩
          rw [hYA, Finset.mem_filter, hSVs, Finset.mem_filter]; exact ⟨⟨hrs, hrb⟩, hd⟩
        · push Not at hd
          have hrt := pos_ne_of_ne_tv (hneU r hrU)
          let z : SV t := ⟨(r.1.1, false), Or.inr ⟨hd.1, hrt⟩⟩
          have hzU : z ∉ U := fun h => hd.2 z h rfl
          obtain ⟨r', hr'U, hr', hrel', hfl'⟩ := walk z hzU
          refine ⟨r', Finset.mem_union_left _ ?_, hr'U, ?_⟩
          · rw [hSP, Finset.mem_filter]; exact ⟨(mem_starts r').2 ⟨hr'U, hr'⟩, hfl' htU⟩
          · refine (hrel'.tail ⟨rung_adj σ z r rfl (by simp [z, hrb]), hzU, hrU⟩).trans hrel)
    have hB := odd_le_of_reps (Gt σ t) U (SVs ∪ XB) (by
      intro x hx
      obtain ⟨r, hrU, hr, hrel, hfl⟩ := walk x hx
      have hrs : r ∈ starts := (mem_starts r).2 ⟨hrU, hr⟩
      cases hxb : x.1.2
      · have hrb : r.1.2 = false := (hfl htU).trans hxb
        by_cases hd : ∃ z ∈ U, z.1 = (r.1.1, true)
        · refine ⟨r, Finset.mem_union_right _ ?_, hrU, hrel⟩
          rw [hXB, Finset.mem_filter, hSP, Finset.mem_filter]; exact ⟨⟨hrs, hrb⟩, hd⟩
        · push Not at hd
          let w : SV t := ⟨(r.1.1, true), Or.inl rfl⟩
          have hwU : w ∉ U := fun h => hd w h rfl
          obtain ⟨r', hr'U, hr', hrel', hfl'⟩ := walk w hwU
          refine ⟨r', Finset.mem_union_left _ ?_, hr'U, ?_⟩
          · rw [hSVs, Finset.mem_filter]; exact ⟨(mem_starts r').2 ⟨hr'U, hr'⟩, hfl' htU⟩
          · refine (hrel'.tail ⟨rung_adj σ w r rfl (by simp [w, hrb]), hwU, hrU⟩).trans hrel
      · refine ⟨r, Finset.mem_union_left _ ?_, hrU, hrel⟩
        rw [hSVs, Finset.mem_filter]; exact ⟨hrs, (hfl htU).trans hxb⟩)
    have hA' := Finset.card_union_le SP YA
    have hB' := Finset.card_union_le SVs XB
    omega
  · ----- REACH Case 1: t ∉ U
    have hc := odd_le_of_reps (Gt σ t) U starts (by
      intro x hx
      obtain ⟨r, hrU, hr, hrel, -⟩ := walk x hx
      exact ⟨r, (mem_starts r).2 ⟨hrU, hr⟩, hrU, hrel⟩)
    have hsub : starts ⊆ insert (tv t) (starts.erase (tv t)) := by
      intro x hx
      by_cases h : x = tv t
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_erase.2 ⟨h, hx⟩))
    have h2 : (starts.erase (tv t)).card ≤ U.card := by
      have key : ∀ x ∈ starts.erase (tv t), x ≠ tv t ∧ par σ ht0 x ∈ U := by
        intro x hx
        obtain ⟨hne, hxs⟩ := Finset.mem_erase.1 hx
        obtain ⟨_, h⟩ := (mem_starts x).1 hxs
        exact ⟨hne, h.resolve_left hne⟩
      refine Finset.card_le_card_of_injOn (par σ ht0) ?_ ?_
      · intro x hx; exact (key x hx).2
      · intro x hx y hy hxy
        exact par_inj σ ht0 x y (key x hx).1 (key y hy).1 hxy
          (fun e => htU (e ▸ (key x hx).2))
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

theorem card_SV (ht0 : t.val ≠ 0) : Fintype.card (SV t) + 2 = 2 * n := by
  rw [Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Bool))) (Ok t)
  let o : Fin n := ⟨0, by have := t.isLt; omega⟩
  have hot : o ≠ t := fun e => ht0 (by rw [← e])
  have h2 : (Finset.univ : Finset (Fin n × Bool)).filter (fun p => ¬ Ok t p) =
      {(o, false), (t, false)} := by
    ext ⟨v, b⟩
    simp only [Ok, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    cases b <;> simp [o, Fin.ext_iff]; omega
  rw [h2, Finset.card_pair (by simp [hot])] at h1
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  have e : (Finset.univ.filter (fun x => Ok t x)).card = (Finset.univ.filter (Ok t)).card := rfl
  omega
end RhoMin

open RhoMin
open SimpleGraph
variable {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : Fin n}

theorem solution (ht0 : t.val ≠ 0) : ∃ M : (Gt σ t).Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u
  have heven : Even (Fintype.card (SV t)) := ⟨n - 1, by have := card_SV (t := t) ht0; omega⟩
  have := not_violator (Gt σ t) u.toFinset heven (comps_le σ ht0 u.toFinset)
  rwa [Set.coe_toFinset] at this
