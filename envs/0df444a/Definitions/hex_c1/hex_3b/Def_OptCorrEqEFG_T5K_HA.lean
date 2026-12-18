-- Prove2me | Definitions.hex_c1.hex_3b.Def_OptCorrEqEFG_T5K_HA
-- name    : OptCorrEqEFG_T5K_HA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:05:28.716361+00:00
-- url     : https://prove2.me/theorems/c13b3d0a-9fda-5655-92e6-bbd32ce1e76d
-- title:
--   Theorem 5 proof library: monomial games
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the extensive-form semantics of monomial games: the game data is valid (well-formed, perfect recall), its action triples are two actions per player, and in every behavioral Nash equilibrium each player plays action 1 with probability 1 when its gain is positive and with probability 0 when its gain is negative.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
import Definitions.hex_63.hex_5c.Def_OptCorrEqEFG_P3K_SEMR
section PK_Sol5_HA_Idx
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace OptCorrEqEFG.T5H.HA
open OptCorrEqEFG OptCorrEqEFG.EFG FixpReciprocal OptCorrEqEFG.P3.SemRel
theorem len_fm {α : Type} (X : ℕ → List α) (m : ℕ) :
    ((List.range m).flatMap X).length = ∑ i ∈ Finset.range m, (X i).length := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ih]
theorem get_fm {α : Type} (X : ℕ → List α) (m k j : ℕ) (hk : k < m) (hj : j < (X k).length) :
    ((List.range m).flatMap X)[(∑ i ∈ Finset.range k, (X i).length) + j]? = (X k)[j]? := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · have hle : ∑ i ∈ Finset.range (k+1), (X i).length ≤ ∑ i ∈ Finset.range m, (X i).length :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
      rw [Finset.sum_range_succ] at hle
      rw [List.getElem?_append_left (by rw [len_fm]; omega), ih h]
    · rw [List.getElem?_append_right (by rw [len_fm]; omega), len_fm]
      congr 1; omega
theorem geom (n : ℕ) : ∑ ℓ ∈ Finset.range n, 2 ^ ℓ = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have := Nat.one_le_two_pow (n := n); omega
theorem get_lv {α : Type} (g : ℕ → ℕ → α) (m ℓ b : ℕ) (hℓ : ℓ < m) (hb : b < 2 ^ ℓ) :
    ((List.range m).flatMap fun ℓ => (List.range (2 ^ ℓ)).map (g ℓ))[(2 ^ ℓ - 1) + b]? =
      some (g ℓ b) := by
  have := get_fm (fun ℓ => (List.range (2 ^ ℓ)).map (g ℓ)) m ℓ b hℓ (by simpa using hb)
  simp only [List.length_map, List.length_range] at this
  rw [geom] at this; rw [this]; simp [hb]
theorem relabel_symm {V W : Type} (K : EFG W) (e : V ≃ W) : (K.relabel e.symm).relabel e = K := by
  rcases K with ⟨n, a, k, i⟩
  simp only [relabel, Equiv.symm_symm, Equiv.apply_symm_apply]
  congr 1
  funext w
  cases h : i w with
  | none => rfl
  | some p => rcases p with ⟨u, l⟩; simp
theorem take_sum {α : Type} (l : List α) (f : α → ℕ) (d : α) (k : ℕ) (hk : k ≤ l.length) :
    ((l.take k).map f).sum = ∑ i ∈ Finset.range k, f (l.getD i d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), List.take_add_one, List.map_append,
      List.sum_append]
    congr 1
    have hk' : k < l.length := by omega
    simp [List.getElem?_eq_getElem hk', List.getD_eq_getElem?_getD]
variable (s : MSpec)
def Lj (j : ℕ) : ℕ := (movers (s.loc j)).length
def mv (j k : ℕ) : ℕ := (movers (s.loc j)).getD k 0
theorem E_eq : s.E = s.monos.length + s.np := by simp [MSpec.E, MSpec.locals]
theorem loc_mono (j : ℕ) (hj : j < s.monos.length) : s.loc j = s.monos[j] := by
  simp [MSpec.loc, MSpec.locals, List.getD_eq_getElem?_getD, List.getElem?_append_left hj, hj]
theorem loc_dummy (i : ℕ) (hi : i < s.np) : s.loc (s.monos.length + i) = ⟨i, 0, 0, []⟩ := by
  simp [MSpec.loc, MSpec.locals, List.getD_eq_getElem?_getD, hi]
theorem loc_cases (j : ℕ) (hj : j < s.E) :
    s.loc j ∈ s.monos ∨ ∃ i < s.np, s.loc j = ⟨i, 0, 0, []⟩ := by
  rw [E_eq] at hj
  by_cases h : j < s.monos.length
  · left; rw [loc_mono s j h]; exact List.getElem_mem h
  · right; refine ⟨j - s.monos.length, by omega, ?_⟩
    have := loc_dummy s (j - s.monos.length) (by omega)
    rwa [show s.monos.length + (j - s.monos.length) = j by omega] at this
theorem locWF (h : s.WF) (j : ℕ) (hj : j < s.E) :
    (∀ m ∈ movers (s.loc j), m < s.np) ∧ (movers (s.loc j)).Nodup ∧ (s.loc j).act < 2 := by
  rcases loc_cases s j hj with hm | ⟨i, hi, he⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := h _ hm
    refine ⟨?_, h4, h2⟩
    intro m hm'; simp only [movers, List.mem_cons] at hm'
    rcases hm' with rfl | hm'
    · exact h1
    · exact h3 m hm'
  · rw [he]; simp [movers, hi]
theorem mv_lt (h : s.WF) (j : ℕ) (hj : j < s.E) (k : ℕ) (hk : k < Lj s j) : mv s j k < s.np := by
  apply (locWF s h j hj).1
  simp only [mv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem _
theorem Lj_pos (j : ℕ) : 0 < Lj s j := by simp [Lj, movers]
def sz (j : Fin s.E) : ℕ := ∑ ℓ : Fin (Lj s j.val + 1), 2 ^ ℓ.val
abbrev Node := Unit ⊕ (Σ j : Fin s.E, Σ ℓ : Fin (Lj s j.val + 1), Fin (2 ^ ℓ.val))
instance instDecNode : DecidableEq (Node s) := by unfold Node; infer_instance
instance instFinNode : Fintype (Node s) := by unfold Node; infer_instance
def T (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (2 ^ (Lj s i + 1) - 1)
def eqv0 : Node s ≃ Fin (1 + ∑ j, sz s j) :=
  (Equiv.sumCongr finOneEquiv.symm
    ((Equiv.sigmaCongrRight fun j : Fin s.E =>
      (finSigmaFinEquiv : (Σ ℓ : Fin (Lj s j.val + 1), Fin (2 ^ ℓ.val)) ≃ Fin (sz s j))).trans
      (finSigmaFinEquiv : (Σ j : Fin s.E, Fin (sz s j)) ≃ Fin (∑ j, sz s j)))).trans
    (finSumFinEquiv : Fin 1 ⊕ Fin (∑ j, sz s j) ≃ Fin (1 + ∑ j, sz s j))
def idx : Node s → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨j, ℓ, b⟩ => 1 + (T s j.val + ((2 ^ ℓ.val - 1) + b.val))
theorem sz_eq (j : Fin s.E) : sz s j = 2 ^ (Lj s j.val + 1) - 1 := by
  rw [sz, Fin.sum_univ_eq_sum_range (fun ℓ => 2 ^ ℓ), geom]
theorem eqv0_val (u : Node s) : (eqv0 s u).val = idx s u := by
  rcases u with _ | ⟨j, ℓ, b⟩
  · show ((finSumFinEquiv : Fin 1 ⊕ Fin (∑ j, sz s j) ≃ Fin (1 + ∑ j, sz s j))
      (Sum.inl (finOneEquiv.symm ()))).val = 0
    simp
  · show ((finSumFinEquiv : Fin 1 ⊕ Fin (∑ j, sz s j) ≃ Fin (1 + ∑ j, sz s j))
      (Sum.inr ((finSigmaFinEquiv : (Σ j : Fin s.E, Fin (sz s j)) ≃ Fin (∑ j, sz s j))
        ⟨j, (finSigmaFinEquiv : (Σ ℓ : Fin (Lj s j.val + 1), Fin (2 ^ ℓ.val)) ≃ Fin (sz s j))
          ⟨ℓ, b⟩⟩))).val = _
    rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finSigmaFinEquiv_apply]
    simp only [idx]
    rw [finSigmaFinEquiv_apply]
    simp only [Fin.val_castLE, sz_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (Lj s i + 1) - 1),
      Fin.sum_univ_eq_sum_range (fun i => 2 ^ i), geom, T]
theorem len_sub (j : ℕ) : (s.subNodes j).length = 2 ^ (Lj s j + 1) - 1 := by
  simp only [MSpec.subNodes, len_fm, List.length_map, List.length_range]
  exact geom _
theorem len_nodes : (monoData s).nodes.length = 1 + ∑ j, sz s j := by
  simp only [monoData, List.length_cons, len_fm, len_sub]
  rw [← Fin.sum_univ_eq_sum_range (fun j => 2 ^ (Lj s j + 1) - 1)]
  simp only [sz_eq]; omega
def eqv : Node s ≃ Fin (monoData s).nodes.length := (eqv0 s).trans (finCongr (len_nodes s).symm)
theorem eqv_val (u : Node s) : (eqv s u).val = idx s u := by
  simp [eqv, eqv0_val]
theorem base_eq (j : ℕ) (hj : j ≤ s.E) : s.base j = 1 + T s j := by
  rw [MSpec.base, take_sum _ _ ⟨0, 0, 0, []⟩ _ hj]; rfl
def rowI (j ℓ b : ℕ) : FlatKind × Option (ℕ × (ℚ ⊕ ℕ)) :=
  (if ℓ < Lj s j then FlatKind.player (mv s j ℓ) 0 else FlatKind.leaf (s.leafPay (s.loc j) b),
   if ℓ = 0 then some (0, Sum.inl (1 / (s.E : ℚ)))
   else some (s.base j + 2 ^ (ℓ - 1) - 1 + b / 2, Sum.inr (b % 2)))
def row : Node s → FlatKind × Option (ℕ × (ℚ ⊕ ℕ))
  | Sum.inl _ => (FlatKind.chance, none)
  | Sum.inr ⟨j, ℓ, b⟩ => rowI s j.val ℓ.val b.val
theorem subNodes_eq (j : ℕ) : s.subNodes j =
    (List.range (Lj s j + 1)).flatMap fun ℓ => (List.range (2 ^ ℓ)).map (rowI s j ℓ) := rfl
theorem nodes_get (u : Node s) : (monoData s).nodes.get (eqv s u) = row s u := by
  have h2 : (monoData s).nodes[(eqv s u).val]? = some (row s u) := by
    rw [eqv_val]
    rcases u with _ | ⟨j, ℓ, b⟩
    · rfl
    · simp only [idx, row]
      change ((FlatKind.chance, none) :: (List.range s.E).flatMap s.subNodes)[1 + _]? = _
      rw [Nat.add_comm 1, List.getElem?_cons_succ]
      have hT : T s j.val = ∑ i ∈ Finset.range j.val, (s.subNodes i).length :=
        Finset.sum_congr rfl (fun i _ => (len_sub s i).symm)
      have hb := b.isLt
      have hl := ℓ.isLt
      have h2l : 2 ^ ℓ.val ≤ 2 ^ Lj s j.val := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hT, get_fm _ _ _ _ j.isLt (by rw [len_sub, pow_succ]; omega), subNodes_eq,
        get_lv _ _ _ _ hl hb]
  rw [List.get_eq_getElem]
  exact Option.some_injective _ ((List.getElem?_eq_getElem _).symm.trans h2)
abbrev H := (monoData s).toEFG
abbrev G := (H s).relabel (eqv s).symm
def fk (n : ℕ) : FlatKind → NodeKind n
  | FlatKind.leaf u => NodeKind.leaf (fun i => u.getD i.val 0)
  | FlatKind.chance => NodeKind.chance
  | FlatKind.player i I => if h : i < n then NodeKind.player ⟨i, h⟩ I else NodeKind.chance
theorem G_kind (u : Node s) : (G s).kind u = fk s.np (row s u).1 := by
  change fk s.np ((monoData s).nodes.get ((eqv s).symm.symm u)).1 = _
  rw [Equiv.symm_symm, nodes_get]
theorem G_inEdge (u : Node s) : (G s).inEdge u =
    ((H s).inEdge (eqv s u)).map (fun (w, l) => ((eqv s).symm w, l)) := rfl
theorem H_inEdge (u : Node s) : (H s).inEdge (eqv s u) =
    match (row s u).2 with
    | none => none
    | some (p, l) => if h : p < (monoData s).nodes.length then
        some ((⟨p, h⟩ : Fin (monoData s).nodes.length), l) else none := by
  change (match ((monoData s).nodes.get (eqv s u)).2 with
    | none => none
    | some (p, l) => if h : p < (monoData s).nodes.length then
        some ((⟨p, h⟩ : Fin (monoData s).nodes.length), l) else none) = _
  rw [nodes_get]
theorem fin_idx (w : Node s) (h : idx s w < (monoData s).nodes.length) :
    (eqv s).symm (Fin.mk (idx s w) h) = w := by
  rw [Equiv.symm_apply_eq]; ext; rw [eqv_val]
theorem inEdge_of (u w : Node s) (l : ℚ ⊕ ℕ) (h : (row s u).2 = some (idx s w, l)) :
    (G s).inEdge u = some (w, l) := by
  rw [G_inEdge, H_inEdge, h]
  have hw : idx s w < (monoData s).nodes.length := by
    rw [← eqv_val]; exact (eqv s w).isLt
  simp [hw, fin_idx]
theorem inEdge_root : (G s).inEdge (Sum.inl ()) = none := by
  rw [G_inEdge, H_inEdge]; rfl
theorem kind_root : (G s).kind (Sum.inl ()) = NodeKind.chance := by
  rw [G_kind]; rfl
theorem inEdge_zero (j : Fin s.E) (h : 0 < Lj s j.val + 1) (b : Fin (2 ^ 0)) :
    (G s).inEdge (Sum.inr ⟨j, ⟨0, h⟩, b⟩) = some (Sum.inl (), Sum.inl (1 / (s.E : ℚ))) :=
  inEdge_of s _ (Sum.inl ()) _ (by simp [row, rowI, idx])
theorem inEdge_succ (j : Fin s.E) (ℓ : ℕ) (h : ℓ + 1 < Lj s j.val + 1) (b : Fin (2 ^ (ℓ + 1))) :
    (G s).inEdge (Sum.inr ⟨j, ⟨ℓ + 1, h⟩, b⟩) =
      some (Sum.inr ⟨j, ⟨ℓ, by omega⟩, ⟨b.val / 2, by
        have := b.isLt; simp only [pow_succ] at this ⊢; omega⟩⟩, Sum.inr (b.val % 2)) := by
  apply inEdge_of
  simp only [row, rowI, idx, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [base_eq s j.val j.isLt.le]
  have := Nat.one_le_two_pow (n := ℓ)
  congr 2; omega
theorem kind_inr (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val)) :
    (G s).kind (Sum.inr ⟨j, ℓ, b⟩) =
      fk s.np (if ℓ.val < Lj s j.val then FlatKind.player (mv s j.val ℓ.val) 0
        else FlatKind.leaf (s.leafPay (s.loc j.val) b.val)) := by
  rw [G_kind]; rfl
end OptCorrEqEFG.T5H.HA

end PK_Sol5_HA_Idx

section PK_Sol5_HA_WF
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace OptCorrEqEFG.T5H.HA
open OptCorrEqEFG OptCorrEqEFG.EFG FixpReciprocal OptCorrEqEFG.P3.SemRel
section Gen
variable {V : Type} [Fintype V] [DecidableEq V] (K : EFG V)
theorem path_succ' (r : V → ℕ) (hr : ∀ v u l, K.inEdge v = some (u, l) → r u < r v)
    {w u : V} {l} (e : K.inEdge w = some (u, l)) :
    K.path w = K.path u ++ [(u, l)] := by
  classical
  let below (v : V) := Finset.univ.filter (fun z => r z < r v)
  have smaller {x y : V} (h : r x < r y) : (below x).card < (below y).card := by
    apply Finset.card_lt_card
    have sub : below x ⊆ below y := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2 : r z < r x).trans h⟩
    apply (Finset.ssubset_iff_of_subset sub).2
    exact ⟨x, by simp [below, h], by simp [below]⟩
  have stable (k : ℕ) (v : V) (hk : (below v).card ≤ k) :
      K.pathAux (k+1) v = K.pathAux k v := by
    induction k generalizing v with
    | zero =>
      cases he : K.inEdge v with
      | none => simp [pathAux, he]
      | some pl => obtain ⟨p, b⟩ := pl; have := smaller (hr v p b he); omega
    | succ k ih =>
      cases he : K.inEdge v with
      | none => simp [pathAux, he]
      | some pl =>
        obtain ⟨p, b⟩ := pl
        have h := smaller (hr v p b he)
        simpa only [pathAux, he, List.append_cancel_right_eq] using
          congrArg (fun t => t ++ [(p, b)]) (ih p (by omega))
  unfold path
  rw [← stable (Fintype.card V) w (Finset.card_le_univ _)]
  simp only [pathAux, e]
theorem root_path' {w : V} (e : K.inEdge w = none) : K.path w = [] := by
  unfold path
  cases Fintype.card V <;> simp [pathAux, e]
end Gen
variable (s : MSpec)
theorem node_eq (j j' : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (ℓ' : Fin (Lj s j'.val + 1))
    (b : Fin (2 ^ ℓ.val)) (b' : Fin (2 ^ ℓ'.val)) :
    (Sum.inr ⟨j, ℓ, b⟩ : Node s) = Sum.inr ⟨j', ℓ', b'⟩ ↔
      j = j' ∧ ℓ.val = ℓ'.val ∧ b.val = b'.val := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, h1, h2⟩
    obtain ⟨ℓ, hℓ⟩ := ℓ; obtain ⟨ℓ', hℓ'⟩ := ℓ'
    simp only at h1; subst h1
    obtain ⟨b, hb⟩ := b; obtain ⟨b', hb'⟩ := b'
    simp only at h2; subst h2; rfl
theorem inEdge_root_ne (v : Node s) (l : ℚ ⊕ ℕ) (u : Node s)
    (h : (G s).inEdge v = some (u, l)) :
    ∃ (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val)), v = Sum.inr ⟨j, ℓ, b⟩ := by
  rcases v with _ | ⟨j, ℓ, b⟩
  · rw [inEdge_root] at h; cases h
  · exact ⟨j, ℓ, b, rfl⟩
theorem n_eq : (G s).n = s.np := rfl
theorem numInfo_eq (i : Fin (G s).n) : (G s).numInfo i = 1 := by
  have hi : i.val < s.np := i.isLt
  show ((monoData s).acts.getD i.val []).length = 1
  simp [monoData, List.getD_eq_getElem?_getD, hi]
theorem numAct_eq (i : Fin (G s).n) : (G s).numAct i 0 = 2 := by
  have hi : i.val < s.np := i.isLt
  show ((monoData s).acts.getD i.val []).getD 0 0 = 2
  simp [monoData, List.getD_eq_getElem?_getD, hi]
theorem kind_player (h : s.WF) (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val))
    (hℓ : ℓ.val < Lj s j.val) :
    (G s).kind (Sum.inr ⟨j, ℓ, b⟩) = NodeKind.player ⟨mv s j.val ℓ.val, mv_lt s h _ j.isLt _ hℓ⟩ 0 := by
  rw [kind_inr, if_pos hℓ]
  show (if h : mv s j.val ℓ.val < s.np then NodeKind.player ⟨_, h⟩ 0 else NodeKind.chance) = _
  rw [dif_pos (mv_lt s h _ j.isLt _ hℓ)]
theorem kind_leaf (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val))
    (hℓ : ¬ ℓ.val < Lj s j.val) :
    (G s).kind (Sum.inr ⟨j, ℓ, b⟩) =
      NodeKind.leaf (fun i => (s.leafPay (s.loc j.val) b.val).getD i.val 0) := by
  rw [kind_inr, if_neg hℓ]; rfl
def lev : Node s → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨_, ℓ, _⟩ => ℓ.val + 1
theorem edge_cases (v u : Node s) (l : ℚ ⊕ ℕ) (h : (G s).inEdge v = some (u, l)) :
    ∃ (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val)), v = Sum.inr ⟨j, ℓ, b⟩ ∧
      ((ℓ.val = 0 ∧ u = Sum.inl () ∧ l = Sum.inl (1 / (s.E : ℚ))) ∨
       (∃ (k : Fin (Lj s j.val + 1)) (b' : Fin (2 ^ k.val)), ℓ.val = k.val + 1 ∧
          b'.val = b.val / 2 ∧ u = Sum.inr ⟨j, k, b'⟩ ∧ l = Sum.inr (b.val % 2))) := by
  obtain ⟨j, ⟨ℓ, hℓ⟩, b, rfl⟩ := inEdge_root_ne s v l u h
  refine ⟨j, ⟨ℓ, hℓ⟩, b, rfl, ?_⟩
  cases ℓ with
  | zero =>
    rw [inEdge_zero] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  | succ k =>
    rw [inEdge_succ] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨_, _, rfl, rfl, h.1.symm, h.2.symm⟩
theorem lev_lt (v u : Node s) (l : ℚ ⊕ ℕ) (h : (G s).inEdge v = some (u, l)) : lev s u < lev s v := by
  obtain ⟨j, ℓ, b, rfl, (⟨h0, rfl, -⟩ | ⟨k, b', hk, -, rfl, -⟩)⟩ := edge_cases s v u l h
  · simp [lev]
  · simp [lev, hk]
theorem parent_lt (v u : Node s) (l : ℚ ⊕ ℕ) (h : (G s).inEdge v = some (u, l)) :
    u = Sum.inl () ∨ ∃ (j : Fin s.E) (k : Fin (Lj s j.val + 1)) (b' : Fin (2 ^ k.val)),
      k.val < Lj s j.val ∧ u = Sum.inr ⟨j, k, b'⟩ := by
  obtain ⟨j, ℓ, b, rfl, (⟨h0, rfl, -⟩ | ⟨k, b', hk, -, rfl, -⟩)⟩ := edge_cases s v u l h
  · exact Or.inl rfl
  · exact Or.inr ⟨j, k, b', by have := ℓ.isLt; omega, rfl⟩
theorem chance_root (h : s.WF) (u : Node s) (hc : (G s).kind u = NodeKind.chance)
    (hp : ∃ v l, (G s).inEdge v = some (u, l)) : u = Sum.inl () := by
  obtain ⟨v, l, he⟩ := hp
  rcases parent_lt s v u l he with rfl | ⟨j, k, b', hk, rfl⟩
  · rfl
  · rw [kind_player s h _ _ _ hk] at hc; cases hc
open Classical in
theorem chance_sum_root (hnp : 0 < s.np) :
    ∑ v ∈ Finset.univ.filter (fun v => ∃ l, (G s).inEdge v = some (Sum.inl (), l)),
      (G s).edgeProb v = 1 := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hroot : ¬ ∃ l, (G s).inEdge (Sum.inl ()) = some (Sum.inl (), l) := by
    rw [inEdge_root]; simp
  rw [Fintype.sum_unique, if_neg hroot, zero_add, Fintype.sum_sigma]
  have hE : (0 : ℝ) < s.E := by rw [E_eq]; exact_mod_cast (by omega)
  have key (j : Fin s.E) : ∑ x : (Σ ℓ : Fin (Lj s j.val + 1), Fin (2 ^ ℓ.val)),
      (if ∃ l, (G s).inEdge (Sum.inr ⟨j, x⟩) = some (Sum.inl (), l) then
        (G s).edgeProb (Sum.inr ⟨j, x⟩) else 0) = 1 / (s.E : ℝ) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single ⟨0, by omega⟩]
    · have : (2 : ℕ) ^ (⟨0, by omega⟩ : Fin (Lj s j.val + 1)).val = 1 := rfl
      rw [Fintype.sum_eq_single ⟨0, by simp⟩]
      · rw [if_pos ⟨_, inEdge_zero s j _ _⟩, EFG.edgeProb, inEdge_zero]
        push_cast; ring
      · intro b hb; exfalso; apply hb; ext; have := b.isLt; simp at this; omega
    · rintro ⟨ℓ, hℓ⟩ hne
      apply Finset.sum_eq_zero; intro b _
      cases ℓ with
      | zero => exact absurd rfl hne
      | succ k =>
        rw [if_neg]; rintro ⟨l, hl⟩; rw [inEdge_succ] at hl; simp at hl
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem player_cases (h : s.WF) (u : Node s) (i : Fin (G s).n) (I : ℕ)
    (hu : (G s).kind u = NodeKind.player i I) :
    ∃ (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val)), u = Sum.inr ⟨j, ℓ, b⟩ ∧
      ℓ.val < Lj s j.val ∧ i.val = mv s j.val ℓ.val ∧ I = 0 := by
  rcases u with _ | ⟨j, ℓ, b⟩
  · rw [kind_root] at hu; cases hu
  · by_cases hℓ : ℓ.val < Lj s j.val
    · rw [kind_player s h _ _ _ hℓ] at hu
      injection hu with h1 h2
      exact ⟨j, ℓ, b, rfl, hℓ, by rw [← h1], h2.symm⟩
    · rw [kind_leaf s _ _ _ hℓ] at hu; cases hu
theorem wf (h : s.WF) (hnp : 0 < s.np) : (G s).WellFormed where
  root_unique := ⟨Sum.inl (), inEdge_root s, fun y hy => by
    rcases y with _ | ⟨j, ⟨ℓ, hℓ⟩, b⟩
    · rfl
    · cases ℓ with
      | zero => rw [inEdge_zero] at hy; cases hy
      | succ k => rw [inEdge_succ] at hy; cases hy⟩
  acyclic := ⟨lev s, lev_lt s⟩
  leaf_noChild := by
    intro v u l he hL
    obtain ⟨pay, hpay⟩ := hL
    rcases parent_lt s v u l he with rfl | ⟨j, k, b', hk, rfl⟩
    · rw [kind_root] at hpay; cases hpay
    · rw [kind_player s h _ _ _ hk] at hpay; cases hpay
  chance_label := by
    intro v u l he hc
    have := chance_root s h u hc ⟨v, l, he⟩; subst this
    obtain ⟨j, ℓ, b, rfl, (⟨-, -, rfl⟩ | ⟨k, b', -, -, hu, -⟩)⟩ := edge_cases s v _ l he
    · exact ⟨_, rfl, by positivity⟩
    · cases hu
  chance_sum := by
    intro u hc
    by_cases hp : ∃ v l, (G s).inEdge v = some (u, l)
    · have := chance_root s h u hc hp; subst this
      exact chance_sum_root s hnp
    · exfalso
      unfold IsChance at hc
      rcases u with _ | ⟨j, ℓ, b⟩
      · exact hp ⟨Sum.inr ⟨⟨0, by rw [E_eq]; omega⟩, ⟨0, by omega⟩, ⟨0, by simp⟩⟩, _, inEdge_zero s _ _ _⟩
      · by_cases hℓ : ℓ.val < Lj s j.val
        · rw [kind_player s h _ _ _ hℓ] at hc; cases hc
        · rw [kind_leaf s _ _ _ hℓ] at hc; cases hc
  player_node := by
    intro u i I hu
    obtain ⟨j, ⟨ℓ, hℓL⟩, b, rfl, hℓ, hi, rfl⟩ := player_cases s h u i I hu
    rw [numInfo_eq, numAct_eq]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro v l he
      obtain ⟨j', ℓ', b', rfl, (⟨-, hu, -⟩ | ⟨k, b'', hk, -, hu, rfl⟩)⟩ := edge_cases s v _ l he
      · cases hu
      · exact ⟨_, rfl, Nat.mod_lt _ (by norm_num)⟩
    · intro a ha
      have hb : b.val < 2 ^ ℓ := b.isLt
      have ha' : a < 2 := ha
      have hℓ' : ℓ < Lj s j.val := hℓ
      refine ⟨Sum.inr ⟨j, ⟨ℓ + 1, by omega⟩, ⟨2 * b.val + a, by
        show 2 * b.val + a < 2 ^ (ℓ + 1); rw [pow_succ]; omega⟩⟩,
        ?_, ?_⟩
      · beta_reduce
        rw [inEdge_succ]
        simp only [Option.some.injEq, Prod.mk.injEq]
        refine ⟨(node_eq s _ _ _ _ _ _).mpr ⟨rfl, rfl, ?_⟩, ?_⟩
        · show (2 * b.val + a) / 2 = b.val; omega
        · congr 1; show (2 * b.val + a) % 2 = a; omega
      · intro y hy
        obtain ⟨j', ℓ', b', rfl, (⟨-, hu, -⟩ | ⟨k, b'', hk, hb'', hu, hl⟩)⟩ := edge_cases s y _ _ hy
        · cases hu
        · obtain ⟨rfl, h1, h2⟩ := (node_eq s _ _ _ _ _ _).mp hu
          simp only [Sum.inr.injEq] at hl
          apply (node_eq s _ _ _ _ _ _).mpr
          refine ⟨rfl, by simp only at h1 ⊢; omega, ?_⟩
          simp only at h2 ⊢; omega
  info_nonempty := by
    intro i I hI
    rw [numInfo_eq] at hI
    have hi : i.val < s.np := i.isLt
    have hj : s.monos.length + i.val < s.E := by rw [E_eq]; omega
    have hL : Lj s (s.monos.length + i.val) = 1 := by simp [Lj, loc_dummy s _ hi, movers]
    refine ⟨Sum.inr ⟨⟨_, hj⟩, ⟨0, by omega⟩, ⟨0, by simp⟩⟩, ?_⟩
    unfold InInfo
    rw [kind_player s h _ _ _ (by simp only; omega)]
    have hm : mv s (s.monos.length + i.val) 0 = i.val := by simp [mv, loc_dummy s _ hi, movers]
    congr 1
    · ext; exact hm
    · omega
theorem path_root : (G s).path (Sum.inl ()) = [] := root_path' _ (inEdge_root s)
theorem path_shape (h : s.WF) (hnp : 0 < s.np) (j : Fin s.E) (ℓ : ℕ) (hℓ : ℓ < Lj s j.val + 1)
    (b : Fin (2 ^ ℓ)) :
    ∀ x ∈ (G s).path (Sum.inr ⟨j, ⟨ℓ, hℓ⟩, b⟩), x.1 = Sum.inl () ∨
      ∃ (k : Fin (Lj s j.val + 1)) (b' : Fin (2 ^ k.val)), k.val < ℓ ∧ x.1 = Sum.inr ⟨j, k, b'⟩ := by
  induction ℓ with
  | zero =>
    rw [path_succ' _ (lev s) (lev_lt s) (inEdge_zero s j hℓ b), path_root]
    intro x hx; simp at hx; left; rw [hx]
  | succ k ih =>
    rw [path_succ' _ (lev s) (lev_lt s) (inEdge_succ s j k hℓ b)]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases ih (by omega) _ x hx with h1 | ⟨k', b', hk', h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨k', b', by omega, h2⟩
    · simp at hx; rw [hx]; exact Or.inr ⟨_, _, by simp, rfl⟩
theorem hist_nil (h : s.WF) (hnp : 0 < s.np) (u : Node s) (i : Fin (G s).n) (I : ℕ)
    (hu : (G s).InInfo i I u) : (G s).hist i u = [] := by
  obtain ⟨j, ⟨ℓ, hℓL⟩, b, rfl, hℓ, hi, rfl⟩ := player_cases s h u i I hu
  unfold hist
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases path_shape s h hnp j ℓ hℓL b x hx with hx1 | ⟨k, b', hk, hx1⟩
  · rw [hx1, kind_root]
  · rw [hx1, kind_player s h _ _ _ (by simp only at hℓ; omega)]
    rcases x.2 with q | a
    · rfl
    · simp only
      split
      swap
      · rfl
      rename_i heq
      exfalso
      have : mv s j.val k.val = mv s j.val ℓ := by rw [← hi]; exact congrArg Fin.val heq
      have hnd := (locWF s h j.val j.isLt).2.1
      simp only [mv, List.getD_eq_getElem?_getD] at this
      rw [List.getElem?_eq_getElem (by unfold Lj at hℓ; simp only at hℓ; omega),
        List.getElem?_eq_getElem (by unfold Lj at hℓ; simp only at hℓ; omega)] at this
      simp only [Option.getD_some] at this
      have := (List.Nodup.getElem_inj_iff hnd).mp this
      simp only at hℓ; omega
theorem pr (h : s.WF) (hnp : 0 < s.np) : (G s).PerfectRecall := by
  intro i I u v hu hv
  rw [hist_nil s h hnp u i I hu, hist_nil s h hnp v i I hv]
end OptCorrEqEFG.T5H.HA

end PK_Sol5_HA_WF

section PK_Sol5_HA_Pay
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace OptCorrEqEFG.T5H.HA
open OptCorrEqEFG OptCorrEqEFG.EFG FixpReciprocal OptCorrEqEFG.P3.SemRel
section Rel
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : EFG V) (e : V ≃ W)
theorem rel_ew (τ : K.BProf) (u : V) (l : ℚ ⊕ ℕ) :
    (K.relabel e).edgeWeight τ (e u, l) = K.edgeWeight τ (u, l) := by
  unfold EFG.edgeWeight
  simp only [relabel, Equiv.symm_apply_apply]
  generalize K.kind u = k
  cases k <;> cases l <;> rfl
theorem rel_reach (τ : K.BProf) (v : V) : (K.relabel e).reach τ (e v) = K.reach τ v := by
  unfold EFG.reach
  rw [rel_path, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact rel_ew K e τ x.1 x.2
theorem rel_bexpPay (τ : K.BProf) (i : Fin K.n) : (K.relabel e).bexpPay τ i = K.bexpPay τ i := by
  unfold EFG.bexpPay
  rw [rel_leaves]
  apply Finset.sum_congr rfl
  intro v _
  rw [rel_reach, rel_util]
end Rel
theorem low_ones (m b : ℕ) : (∀ t < m, b / 2 ^ t % 2 = 1) ↔ b % 2 ^ m = 2 ^ m - 1 := by
  induction m generalizing b with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have hmod : b % 2 ^ (m + 1) = b % 2 + 2 * (b / 2 % 2 ^ m) := by
      rw [pow_succ', Nat.mod_mul]
    have hlt : b / 2 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have h2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    constructor
    · intro H
      have h0 := H 0 (by omega)
      have h1 : b / 2 % 2 ^ m = 2 ^ m - 1 := (ih (b / 2)).mp (fun t ht => by
        have := H (t + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this)
      simp at h0
      rw [hmod, pow_succ]; omega
    · intro H t ht
      rw [hmod, pow_succ] at H
      have h0 : b % 2 = 1 := by omega
      have h1 : b / 2 % 2 ^ m = 2 ^ m - 1 := by omega
      rcases t with _ | t
      · simpa using h0
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact (ih (b / 2)).mpr h1 t (by omega)
theorem all_rev (m : ℕ) (P : ℕ → Prop) : (∀ ℓ < m, P (m - 1 - ℓ)) ↔ ∀ t < m, P t := by
  constructor
  · intro H t ht
    have := H (m - 1 - t) (by omega)
    rwa [show m - 1 - (m - 1 - t) = t by omega] at this
  · intro H ℓ hℓ; exact H _ (by omega)
def bstar (e : Mono) : ℕ := e.act * 2 ^ e.others.length + (2 ^ e.others.length - 1)
theorem leafOK_iff (e : Mono) (_hact : e.act < 2) (b : ℕ) (hb : b < 2 ^ (movers e).length) :
    MSpec.leafOK e b = true ↔ b = bstar e := by
  set m := e.others.length with hm
  have hL : (movers e).length = m + 1 := by simp [movers, hm]
  rw [hL] at hb
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hdiv : b / 2 ^ m < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hb; omega
  have hdm := Nat.div_add_mod b (2 ^ m)
  have hmlt : b % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  unfold MSpec.leafOK
  simp only [hL, Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  rw [show (∀ x, x < m → (b / 2 ^ (m + 1 - 2 - x) % 2 = 1)) ↔ ∀ x < m, b / 2 ^ (m - 1 - x) % 2 = 1 by
    constructor <;> intro H x hx <;> have := H x hx <;>
      rwa [show m + 1 - 2 - x = m - 1 - x by omega] at *]
  rw [all_rev m (fun t => b / 2 ^ t % 2 = 1), low_ones, Nat.mod_eq_of_lt hdiv, bstar, ← hm]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← hdm, h1, h2]; ring
  · rintro rfl
    have hq : (e.act * 2 ^ m + (2 ^ m - 1)) / 2 ^ m = e.act := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega)]
      simp
    have hr : (e.act * 2 ^ m + (2 ^ m - 1)) % 2 ^ m = 2 ^ m - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hq, hr⟩
theorem bstar_lt (e : Mono) (hact : e.act < 2) : bstar e < 2 ^ (movers e).length := by
  have hL : (movers e).length = e.others.length + 1 := by simp [movers]
  rw [hL, pow_succ, bstar]
  have hp : 1 ≤ 2 ^ e.others.length := Nat.one_le_two_pow
  rcases (by omega : e.act = 0 ∨ e.act = 1) with h | h <;> rw [h] <;> omega
theorem bstar_top (e : Mono) (hact : e.act < 2) :
    bstar e / 2 ^ e.others.length % 2 = e.act := by
  have := (leafOK_iff e hact (bstar e) (bstar_lt e hact)).mpr rfl
  unfold MSpec.leafOK at this
  simp only [movers, List.length_cons, Nat.add_sub_cancel, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact this.1
theorem bstar_low (e : Mono) (_hact : e.act < 2) (t : ℕ) (ht : t < e.others.length) :
    bstar e / 2 ^ t % 2 = 1 := by
  have hp : 1 ≤ 2 ^ e.others.length := Nat.one_le_two_pow
  apply (low_ones e.others.length (bstar e)).mpr _ t ht
  rw [bstar, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
theorem list_prod_getD (g : ℕ → ℝ) (l : List ℕ) :
    (l.map g).prod = ∏ k ∈ Finset.range l.length, g (l.getD k 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, ih, mul_comm]
    simp
theorem list_sum_getD {α : Type} (f : α → ℝ) (d : α) (l : List α) :
    ∑ j ∈ Finset.range l.length, f (l.getD j d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp
end OptCorrEqEFG.T5H.HA

end PK_Sol5_HA_Pay

section PK_Sol5_HA_Nash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace OptCorrEqEFG.T5H.HA
open OptCorrEqEFG OptCorrEqEFG.EFG FixpReciprocal OptCorrEqEFG.P3.SemRel
theorem util_nonleaf {V : Type} [Fintype V] [DecidableEq V] (K : EFG V) (v : V)
    (hv : v ∉ K.leaves) (i : Fin K.n) : K.util v i = 0 := by
  have hnl : ¬ K.IsLeaf v := fun hl => hv (by unfold EFG.leaves; simp [hl])
  unfold EFG.util
  split
  · rename_i u hk
    exact absurd ⟨u, hk⟩ hnl
  all_goals rfl
theorem sum_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ a, f a = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; simp [Fin.sum_univ_two]
variable (s : MSpec)
noncomputable def qq (τ : (G s).BProf) (i a : ℕ) : ℝ :=
  if h : i < s.np then (G s).bval τ (⟨i, h⟩ : Fin (G s).n) 0 a else 0
theorem ew_player (h : s.WF) (τ : (G s).BProf) (j : Fin s.E) (k : Fin (Lj s j.val + 1))
    (b' : Fin (2 ^ k.val)) (hk : k.val < Lj s j.val) (a : ℕ) :
    (G s).edgeWeight τ (Sum.inr ⟨j, k, b'⟩, Sum.inr a) = qq s τ (mv s j.val k.val) a := by
  unfold qq
  rw [dif_pos (mv_lt s h _ j.isLt _ hk)]
  unfold EFG.edgeWeight
  rw [kind_player s h _ _ _ hk]
  rfl
theorem ew_root (τ : (G s).BProf) (q : ℚ) :
    (G s).edgeWeight τ (Sum.inl (), Sum.inl q) = q := by
  unfold EFG.edgeWeight
  rw [kind_root]
theorem reach_succ (τ : (G s).BProf) {v u : Node s} {l : ℚ ⊕ ℕ}
    (he : (G s).inEdge v = some (u, l)) :
    (G s).reach τ v = (G s).reach τ u * (G s).edgeWeight τ (u, l) := by
  unfold EFG.reach
  rw [path_succ' _ (lev s) (lev_lt s) he, List.map_append, List.prod_append]
  simp
theorem reach_root (τ : (G s).BProf) : (G s).reach τ (Sum.inl ()) = 1 := by
  unfold EFG.reach; rw [path_root]; simp
theorem reach_eq (h : s.WF) (τ : (G s).BProf) (j : Fin s.E) (ℓ : ℕ) (hℓ : ℓ < Lj s j.val + 1)
    (b : Fin (2 ^ ℓ)) :
    (G s).reach τ (Sum.inr ⟨j, ⟨ℓ, hℓ⟩, b⟩) = (1 / (s.E : ℝ)) *
      ∏ k ∈ Finset.range ℓ, qq s τ (mv s j.val k) (b.val / 2 ^ (ℓ - 1 - k) % 2) := by
  induction ℓ with
  | zero =>
    rw [reach_succ s τ (inEdge_zero s j hℓ b), reach_root, ew_root]
    push_cast; simp
  | succ ℓ ih =>
    rw [reach_succ s τ (inEdge_succ s j ℓ hℓ b), ih (by omega),
      ew_player s h τ j _ _ (by simp only; omega), Finset.prod_range_succ, mul_assoc]
    congr 2
    · apply Finset.prod_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      congr 2
      simp only
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      congr 2; omega
    · simp
theorem util_root (p : Fin (G s).n) : (G s).util (Sum.inl ()) p = 0 := by
  unfold EFG.util; rw [kind_root]
theorem util_player (h : s.WF) (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val))
    (hℓ : ℓ.val < Lj s j.val) (p : Fin (G s).n) : (G s).util (Sum.inr ⟨j, ℓ, b⟩) p = 0 := by
  unfold EFG.util; rw [kind_player s h _ _ _ hℓ]
theorem util_leaf (j : Fin s.E) (ℓ : Fin (Lj s j.val + 1)) (b : Fin (2 ^ ℓ.val))
    (hℓ : ¬ ℓ.val < Lj s j.val) (p : Fin (G s).n) :
    (G s).util (Sum.inr ⟨j, ℓ, b⟩) p =
      if p.val = (s.loc j.val).owner ∧ MSpec.leafOK (s.loc j.val) b.val = true then
        ((s.loc j.val).coef : ℝ) else 0 := by
  have hp : p.val < s.np := p.isLt
  unfold EFG.util; rw [kind_leaf s _ _ _ hℓ]
  simp only [MSpec.leafPay, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hp, Option.map_some, Option.getD_some]
  split_ifs <;> simp
noncomputable def Tm (τ : (G s).BProf) (p : ℕ) (e : Mono) : ℝ :=
  if e.owner = p then (e.coef : ℝ) * qq s τ p e.act * (e.others.map fun o => qq s τ o 1).prod
  else 0
theorem pay_local (h : s.WF) (τ : (G s).BProf) (p : Fin (G s).n) (j : Fin s.E) :
    ∑ x : (Σ ℓ : Fin (Lj s j.val + 1), Fin (2 ^ ℓ.val)),
      (G s).reach τ (Sum.inr ⟨j, x⟩) * (G s).util (Sum.inr ⟨j, x⟩) p =
      (1 / (s.E : ℝ)) * Tm s τ p.val (s.loc j.val) := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single ⟨Lj s j.val, by omega⟩]
  · obtain ⟨-, hnd, hact⟩ := locWF s h j.val j.isLt
    have hL : Lj s j.val = (s.loc j.val).others.length + 1 := by simp [Lj, movers]
    have hstep : ∀ b : Fin (2 ^ Lj s j.val), (G s).reach τ (Sum.inr ⟨j, ⟨Lj s j.val, by omega⟩, b⟩) *
        (G s).util (Sum.inr ⟨j, ⟨Lj s j.val, by omega⟩, b⟩) p =
        (1 / (s.E : ℝ)) * (∏ k ∈ Finset.range (Lj s j.val),
          qq s τ (mv s j.val k) (b.val / 2 ^ (Lj s j.val - 1 - k) % 2)) *
        (if p.val = (s.loc j.val).owner ∧ MSpec.leafOK (s.loc j.val) b.val = true then
          ((s.loc j.val).coef : ℝ) else 0) := by
      intro b
      rw [reach_eq s h τ j _ _ b, util_leaf s j ⟨Lj s j.val, by omega⟩ b (by simp)]
    rw [Finset.sum_congr rfl (fun b _ => hstep b)]
    by_cases hpo : p.val = (s.loc j.val).owner
    · have hbl : bstar (s.loc j.val) < 2 ^ Lj s j.val := bstar_lt _ hact
      rw [Finset.sum_eq_single ⟨bstar (s.loc j.val), hbl⟩]
      · have hok : MSpec.leafOK (s.loc j.val) (bstar (s.loc j.val)) = true :=
          (leafOK_iff _ hact _ hbl).mpr rfl
        simp only [hpo, hok, and_self, if_true, Tm]
        have hprod : ∏ k ∈ Finset.range (Lj s j.val),
            qq s τ (mv s j.val k) (bstar (s.loc j.val) / 2 ^ (Lj s j.val - 1 - k) % 2) =
            qq s τ (s.loc j.val).owner (s.loc j.val).act *
              ((s.loc j.val).others.map fun o => qq s τ o 1).prod := by
          rw [hL, Finset.prod_range_succ', mul_comm, list_prod_getD]
          congr 1
          · simp only [mv, movers, List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
            rw [bstar_top _ hact]
          · apply Finset.prod_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            simp only [mv, movers, List.getD_cons_succ]
            rw [bstar_low _ hact _ (by omega)]
        rw [hprod]; ring
      · intro b _ hne
        have : MSpec.leafOK (s.loc j.val) b.val = false := by
          rw [Bool.eq_false_iff]; intro hk
          exact hne (Fin.ext ((leafOK_iff _ hact _ (by rw [← hL] at *; exact b.isLt)).mp hk))
        simp [this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · simp only [hpo, false_and, if_false, mul_zero, Finset.sum_const_zero, Tm]
      rw [if_neg (Ne.symm hpo)]; ring
  · intro ℓ hne
    apply Finset.sum_eq_zero
    intro b _
    have hℓ : ℓ.val < Lj s j.val := by
      have := ℓ.isLt
      have : ℓ.val ≠ Lj s j.val := fun e => hne (Fin.ext e)
      omega
    rw [util_player s h _ _ _ hℓ]; ring
theorem pay_eq (h : s.WF) (τ : (G s).BProf) (p : Fin (G s).n) :
    (G s).bexpPay τ p = (1 / (s.E : ℝ)) * (s.monos.map (Tm s τ p.val)).sum := by
  unfold EFG.bexpPay
  rw [Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
    rw [util_nonleaf _ v hv]; ring)]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, util_root, mul_zero, zero_add, Fintype.sum_sigma]
  simp_rw [pay_local s h τ p]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => Tm s τ p.val (s.loc j)) s.E]
  show ∑ j ∈ Finset.range s.locals.length, Tm s τ p.val (s.locals.getD j ⟨0, 0, 0, []⟩) = _
  rw [list_sum_getD, MSpec.locals, List.map_append, List.sum_append]
  have : (((List.range s.np).map fun p => (⟨p, 0, 0, []⟩ : Mono)).map (Tm s τ p.val)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp [Tm]
  rw [this, add_zero]
noncomputable def A (q : ℕ → ℝ) (p : ℕ) : ℝ :=
  ((s.monos.filter (fun e => e.owner = p)).map fun e =>
    (if e.act = 1 then (0 : ℝ) else 1) * (e.coef : ℝ) * (e.others.map q).prod).sum
theorem fm_lin (h : s.WF) (τ : (G s).BProf) (p : ℕ) (r : ℝ)
    (h1 : qq s τ p 1 = r) (h0 : qq s τ p 0 = 1 - r) (q : ℕ → ℝ)
    (hq : ∀ o, o ≠ p → o < s.np → qq s τ o 1 = q o) :
    (s.monos.map (Tm s τ p)).sum = A s q p + r * gain s q p := by
  unfold A gain
  have key : ∀ ms : List Mono, (∀ e ∈ ms, e.owner < s.np ∧ e.act < 2 ∧ (∀ o ∈ e.others, o < s.np) ∧
      (movers e).Nodup) →
      (ms.map (Tm s τ p)).sum =
        ((ms.filter (fun e => e.owner = p)).map fun e =>
          (if e.act = 1 then (0 : ℝ) else 1) * (e.coef : ℝ) * (e.others.map q).prod).sum +
        r * ((ms.filter (fun e => e.owner = p)).map fun e =>
          (if e.act = 1 then (1 : ℝ) else -1) * (e.coef : ℝ) * (e.others.map q).prod).sum := by
    intro ms
    induction ms with
    | nil => simp
    | cons e ms ih =>
      intro hms
      have hrest := ih (fun x hx => hms x (List.mem_cons_of_mem _ hx))
      obtain ⟨-, hact, hoth, hnd⟩ := hms e List.mem_cons_self
      rw [List.map_cons, List.sum_cons, hrest, List.filter_cons]
      by_cases ho : e.owner = p
      · simp only [ho, decide_true, if_true, List.map_cons, List.sum_cons, Tm]
        have hpr : (e.others.map fun o => qq s τ o 1) = e.others.map q := by
          apply List.map_congr_left
          intro o hoo
          apply hq o _ (hoth o hoo)
          intro hop
          rw [movers, List.nodup_cons] at hnd
          exact hnd.1 (by rw [← ho, ← hop] at *; exact hoo)
        rw [hpr]
        rcases (by omega : e.act = 0 ∨ e.act = 1) with ha | ha
        · rw [ha, h0]; simp; ring
        · rw [ha, h1]; simp; ring
      · simp only [ho, decide_false, Tm, if_false]
        simp
  apply key
  intro e he
  obtain ⟨h1, h2, h3, h4, -⟩ := h e he
  exact ⟨h1, h2, h3, h4⟩
theorem numAct_eq' (i : Fin (G s).n) (I : Fin ((G s).numInfo i)) : (G s).numAct i I.val = 2 := by
  have h0 : I.val = 0 := by have := I.isLt; have h1 := numInfo_eq s i; omega
  rw [h0, numAct_eq]
def dev (i : Fin (G s).n) (r : ℝ) : (G s).BStrat i := fun _ a => if a.val = 1 then r else 1 - r
theorem dev_strat (i : Fin (G s).n) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (G s).IsBStrat (dev s i r) := by
  intro I
  refine ⟨fun a => ?_, ?_⟩
  · unfold dev; split_ifs <;> linarith
  · rw [sum_two (numAct_eq' s i I)]
    simp [dev]
theorem qq_dev_self (τ : (G s).BProf) (p : ℕ) (hp : p < s.np) (r : ℝ) (a : ℕ) (ha : a < 2) :
    qq s ((G s).bdeviate τ ⟨p, hp⟩ (dev s ⟨p, hp⟩ r)) p a = if a = 1 then r else 1 - r := by
  unfold qq EFG.bval EFG.bdeviate
  rw [dif_pos hp, dif_pos (by rw [numInfo_eq]; omega), dif_pos (by rw [numAct_eq]; omega)]
  simp [dev]
theorem qq_dev_other (τ : (G s).BProf) (p : ℕ) (hp : p < s.np) (r : ℝ) (o a : ℕ) (hne : o ≠ p) :
    qq s ((G s).bdeviate τ ⟨p, hp⟩ (dev s ⟨p, hp⟩ r)) o a = qq s τ o a := by
  unfold qq
  by_cases ho : o < s.np
  · rw [dif_pos ho, dif_pos ho]
    unfold EFG.bval EFG.bdeviate
    have hne' : (⟨o, ho⟩ : Fin (G s).n) ≠ ⟨p, hp⟩ := fun e => hne (congrArg Fin.val e)
    simp only [Function.update_of_ne hne']
  · rw [dif_neg ho, dif_neg ho]
theorem qq_bounds (τ : (G s).BProf) (hb : (G s).IsBehavioral τ) (p : ℕ) (hp : p < s.np) :
    0 ≤ qq s τ p 0 ∧ 0 ≤ qq s τ p 1 ∧ qq s τ p 0 + qq s τ p 1 = 1 := by
  have hI : 0 < (G s).numInfo ⟨p, hp⟩ := by rw [numInfo_eq]; omega
  obtain ⟨hnn, hsum⟩ := hb ⟨p, hp⟩ ⟨0, hI⟩
  rw [sum_two (numAct_eq' s _ _)] at hsum
  have e0 : qq s τ p 0 = τ ⟨p, hp⟩ ⟨0, hI⟩ ⟨0, by rw [numAct_eq']; omega⟩ := by
    unfold qq EFG.bval
    rw [dif_pos hp, dif_pos hI, dif_pos (by rw [numAct_eq]; omega)]
  have e1 : qq s τ p 1 = τ ⟨p, hp⟩ ⟨0, hI⟩ ⟨1, by rw [numAct_eq']; omega⟩ := by
    unfold qq EFG.bval
    rw [dif_pos hp, dif_pos hI, dif_pos (by rw [numAct_eq]; omega)]
  rw [e0, e1]
  exact ⟨hnn _, hnn _, hsum⟩
theorem nash_core (h : s.WF) (τ : (G s).BProf) (hb : (G s).IsBehavioral τ)
    (hn : ∀ (i : Fin (G s).n) (α : (G s).BStrat i), (G s).IsBStrat α →
      (G s).bexpPay ((G s).bdeviate τ i α) i ≤ (G s).bexpPay τ i)
    (p : ℕ) (hp : p < s.np) :
    (0 < gain s (fun o => qq s τ o 1) p → qq s τ p 1 = 1) ∧
      (gain s (fun o => qq s τ o 1) p < 0 → qq s τ p 1 = 0) := by
  obtain ⟨b0, b1, bs⟩ := qq_bounds s τ hb p hp
  set q : ℕ → ℝ := fun o => qq s τ o 1 with hqdef
  set x := qq s τ p 1 with hx
  have hE : (0 : ℝ) < 1 / (s.E : ℝ) := by
    have : (0 : ℝ) < s.E := by rw [E_eq]; exact_mod_cast (by omega)
    positivity
  have base : (G s).bexpPay τ ⟨p, hp⟩ = 1 / (s.E : ℝ) * (A s q p + x * gain s q p) := by
    rw [pay_eq s h]
    congr 1
    exact fm_lin s h τ p x rfl (by linarith) q (fun o _ _ => rfl)
  have devp (r : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) : r * gain s q p ≤ x * gain s q p := by
    have hle := hn ⟨p, hp⟩ (dev s ⟨p, hp⟩ r) (dev_strat s _ r r0 r1)
    rw [base, pay_eq s h] at hle
    have hF := fm_lin s h ((G s).bdeviate τ ⟨p, hp⟩ (dev s ⟨p, hp⟩ r)) p r
      (by rw [qq_dev_self s τ p hp r 1 (by norm_num)]; simp)
      (by rw [qq_dev_self s τ p hp r 0 (by norm_num)]; simp) q
      (fun o ho _ => qq_dev_other s τ p hp r o 1 ho)
    simp only at hF hle
    rw [hF] at hle
    have := le_of_mul_le_mul_left hle hE
    linarith
  constructor
  · intro hg
    have := devp 1 (by norm_num) le_rfl
    have : 1 ≤ x := by nlinarith
    linarith
  · intro hg
    have := devp 0 le_rfl (by norm_num)
    have : x ≤ 0 := by nlinarith
    linarith
theorem nash_of_H (τ : (H s).BProf) (hn : (H s).IsNash τ) :
    ∀ (i : Fin (G s).n) (α : (G s).BStrat i), (G s).IsBStrat α →
      (G s).bexpPay ((G s).bdeviate τ i α) i ≤ (G s).bexpPay τ i := by
  intro i α hα
  calc (G s).bexpPay ((G s).bdeviate τ i α) i = (H s).bexpPay ((H s).bdeviate τ i α) i :=
        rel_bexpPay _ _ _ _
    _ ≤ (H s).bexpPay τ i := hn i α hα
    _ = (G s).bexpPay τ i := (rel_bexpPay _ _ _ _).symm
end OptCorrEqEFG.T5H.HA

end PK_Sol5_HA_Nash

section PK_Sol5_HA
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace OptCorrEqEFG.T5H
open FixpReciprocal OptCorrEqEFG.EFG OptCorrEqEFG.T5H.HA
theorem mono_valid (s : MSpec) (h : s.WF) (hnp : 0 < s.np) : (monoData s).Valid := by
  have hv := OptCorrEqEFG.P3.SemRel.rel_valid (G s) (eqv s) (wf s h hnp) (pr s h hnp)
  rw [relabel_symm] at hv
  refine ⟨by simp [monoData], ?_, ?_, hv.1, hv.2⟩
  · intro e he
    obtain ⟨v, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨u, rfl⟩ := (eqv s).surjective v
    rw [nodes_get]
    rcases u with _ | ⟨j, ℓ, b⟩
    · trivial
    · simp only [row, rowI]
      split_ifs with hℓ
      · exact mv_lt s h _ j.isLt _ hℓ
      · simp [MSpec.leafPay, monoData]
  · intro v p l hp
    obtain ⟨u, rfl⟩ := (eqv s).surjective v
    rw [nodes_get] at hp
    rw [eqv_val]
    rcases u with _ | ⟨j, ℓ, b⟩
    · simp [row] at hp
    · simp only [row, rowI] at hp
      simp only [idx]
      split_ifs at hp with h0
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rw [← hp.1, base_eq s j.val j.isLt.le]
        have h1 : 2 ^ ℓ.val = 2 * 2 ^ (ℓ.val - 1) := by
          rw [← pow_succ']; congr 1; omega
        have h2 := Nat.one_le_two_pow (n := ℓ.val - 1)
        have h3 : b.val / 2 ≤ b.val := Nat.div_le_self _ _
        omega
theorem mono_triples (s : MSpec) :
    actTriples (monoData s) = (List.range s.np).flatMap fun p => [(p, 0, 0), (p, 0, 1)] := by
  unfold actTriples
  show (List.range s.np).flatMap _ = _
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  simp [monoData, List.getD_eq_getElem?_getD, hi, List.range_succ]
theorem idx_triple (n p a : ℕ) (hp : p < n) (ha : a < 2) :
    ((List.range n).flatMap fun p => [(p, 0, 0), (p, 0, 1)]).idxOf (p, 0, a) = 2 * p + a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hpn : p < n
    · rw [List.idxOf_append_of_mem (by simp; refine ⟨p, hpn, by omega⟩), ih hpn]
    · have hpe : p = n := by omega
      subst hpe
      rw [List.idxOf_append_of_notMem (by simp; intro x hx; constructor <;> intro h <;> omega)]
      have hlen : ((List.range p).flatMap fun p => [(p, 0, 0), (p, 0, 1)]).length = 2 * p := by
        rw [len_fm]; simp [mul_comm]
      rw [hlen]
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp
theorem len_triples (s : MSpec) : (actTriples (monoData s)).length = 2 * s.np := by
  rw [mono_triples, len_fm]; simp [mul_comm]
theorem mono_nash (s : MSpec) (h : s.WF) (y : Fin (actTriples (monoData s)).length → ℝ)
    (hb : (monoData s).toEFG.IsBehavioral (bprofOf (monoData s) y))
    (hn : (monoData s).toEFG.IsNash (bprofOf (monoData s) y)) :
    (∀ p, 0 ≤ lookup y (2 * p + 1) ∧ lookup y (2 * p + 1) ≤ 1) ∧
    ∀ p < s.np, (0 < gain s (fun p => lookup y (2 * p + 1)) p → lookup y (2 * p + 1) = 1) ∧
      (gain s (fun p => lookup y (2 * p + 1)) p < 0 → lookup y (2 * p + 1) = 0) := by
  have hq : ∀ p, qq s (bprofOf (monoData s) y) p 1 = lookup y (2 * p + 1) := by
    intro p
    by_cases hp : p < s.np
    · have hI : 0 < (G s).numInfo ⟨p, hp⟩ := by rw [numInfo_eq]; omega
      unfold qq EFG.bval
      rw [dif_pos hp, dif_pos hI, dif_pos (by rw [numAct_eq]; omega)]
      show lookup y ((actTriples (monoData s)).idxOf (p, 0, 1)) = _
      congr 1
      rw [mono_triples, idx_triple _ _ _ hp (by norm_num)]
    · unfold qq lookup
      rw [dif_neg hp, dif_neg (by rw [len_triples]; omega)]
  have hfun : (fun p => lookup y (2 * p + 1)) = fun o => qq s (bprofOf (monoData s) y) o 1 := by
    funext o; rw [hq]
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p < s.np
    · obtain ⟨-, b1, bs⟩ := qq_bounds s (bprofOf (monoData s) y) hb p hp
      obtain ⟨b0, -, -⟩ := qq_bounds s (bprofOf (monoData s) y) hb p hp
      rw [← hq]; constructor <;> linarith
    · have : lookup y (2 * p + 1) = 0 := by
        unfold lookup; rw [dif_neg (by rw [len_triples]; omega)]
      rw [this]; norm_num
  · rw [hfun, ← hq]
    exact nash_core s h (bprofOf (monoData s) y) hb (nash_of_H s _ hn) p hp
end OptCorrEqEFG.T5H

end PK_Sol5_HA


