-- Prove2me | Definitions.hex_40.hex_69.Def_WSR_PKB
-- name    : WSR_PKB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:59.66947+00:00
-- url     : https://prove2.me/theorems/40694d5f-6ad3-50c7-b192-3d2bfe94e990
-- title:
--   Two-master roommates program verification unit WSR_PKB
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bb.hex_cc.Def_WSR_Base
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
theorem space_big (N : ℕ) : 100 * N + 100 ≤ SPACE N := by
  have h1 : 25 ≤ (KM N + 2) ^ 2 := by
    unfold KM; calc 25 = 5 ^ 2 := by norm_num
      _ ≤ (3 * N + 3 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 8 * (N + 4) * 25 ≤ KMSZ N := by
    unfold KMSZ; exact Nat.mul_le_mul_left _ h1
  unfold SPACE GT KMS KB BASE KM at *
  omega
theorem kb_bounds {lim : Limits} {N d h : ℕ} (hok : OkL lim N d h) :
    (100 * (N : ℤ) + 100) ≤ lim.word ∧ 100 * N + 100 ≤ lim.space := by
  have h1 := hok.word
  have h2 := hok.space
  have h3 := space_big N
  have h4 : ((100 * N + 100 : ℕ) : ℤ) ≤ (SPACE N : ℤ) := by exact_mod_cast h3
  push_cast at h4
  refine ⟨by nlinarith, by omega⟩
section
variable {N : ℕ}
theorem loc_isA (D : Instance ℤ N) (s : BatchState N) (x : Fin N) :
    (localInstance D s).isA x = if s.orientA then D.isA x else !D.isA x := by
  unfold localInstance Instance.swap; split <;> simp_all
theorem loc_a (D : Instance ℤ N) (s : BatchState N) (x : Fin N) :
    (localInstance D s).a x = if s.orientA then D.a x else D.b x := by
  unfold localInstance Instance.swap; split <;> simp_all
theorem loc_b (D : Instance ℤ N) (s : BatchState N) (x : Fin N) :
    (localInstance D s).b x = if s.orientA then D.b x else D.a x := by
  unfold localInstance Instance.swap; split <;> simp_all
theorem loc_κ' (D : Instance ℤ N) (s : BatchState N) :
    (localInstance D s).κ = D.κ := by
  unfold localInstance Instance.swap; split <;> rfl
end
theorem loc_wf {N : ℕ} {D : Instance ℤ N} (hD : DenseWF N D) (s : BatchState N) (x : Fin N) :
    0 ≤ (localInstance D s).a x ∧ (localInstance D s).a x < N ∧
    0 ≤ (localInstance D s).b x ∧ (localInstance D s).b x < N := by
  obtain ⟨-, ha, hb, -⟩ := hD
  rw [loc_a, loc_b]
  have := ha x; have := hb x
  split <;> omega
theorem onO_iff {N : ℕ} (x : Fin N) (o : Option (ActualEdge N)) :
    onO x o = true ↔ ((x : ℕ) : ℤ) = eU N o ∨ ((x : ℕ) : ℤ) = eV N o := by
  cases o with
  | none => simp [onO, eU, eV]; omega
  | some e =>
    simp only [onO, eU, eV, decide_eq_true_eq]
    constructor
    · rintro (h | h) <;> simp [h]
    · rintro (h | h)
      · left; exact Fin.ext (by exact_mod_cast h)
      · right; exact Fin.ext (by exact_mod_cast h)
def anyZ (x : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | p :: ps => decide (x = p.1) || decide (x = p.2) || anyZ x ps
def mateZ (x : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => x
  | p :: ps => if x = p.1 then p.2 else if x = p.2 then p.1 else mateZ x ps
def pairsOf (N : ℕ) (L : List (Option (ActualEdge N))) : List (ℤ × ℤ) :=
  L.map fun o => (eU N o, eV N o)
theorem anyZ_inVB {N : ℕ} (L : List (Option (ActualEdge N))) (x : Fin N) :
    anyZ ((x : ℕ) : ℤ) (pairsOf N L) = inVB L x := by
  induction L with
  | nil => simp [anyZ, pairsOf, inVB]
  | cons o L ih =>
    simp only [pairsOf, List.map_cons, anyZ] at ih ⊢
    rw [ih]
    simp only [inVB, List.any_cons]
    have := onO_iff x o
    cases h : onO x o
    · simp [h] at this; simp [this.1, this.2]
    · simp [h] at this
      rcases this with h1 | h1 <;> simp [h1]
theorem mateZ_mateL {N : ℕ} (L : List (Option (ActualEdge N))) (x : Fin N) :
    mateZ ((x : ℕ) : ℤ) (pairsOf N L) = ((mateL L x : ℕ) : ℤ) := by
  induction L with
  | nil => simp [mateZ, pairsOf, mateL]
  | cons o L ih =>
    simp only [pairsOf, List.map_cons, mateZ] at ih ⊢
    cases o with
    | none =>
      rw [show eU N none = N from rfl, show eV N none = N from rfl]
      simp only [mateL]
      have : ((x : ℕ) : ℤ) ≠ N := by have := x.isLt; omega
      simp only [this, if_false]; exact ih
    | some e =>
      rw [show eU N (some e) = ((e.1 : ℕ) : ℤ) from rfl, show eV N (some e) = ((e.2 : ℕ) : ℤ) from rfl]
      simp only [mateL]
      by_cases h1 : x = e.1
      · subst h1; simp
      · have h1' : ((x : ℕ) : ℤ) ≠ ((e.1 : ℕ) : ℤ) := fun h => h1 (Fin.ext (by exact_mod_cast h))
        by_cases h2 : x = e.2
        · subst h2; simp [h1, h1']
        · have h2' : ((x : ℕ) : ℤ) ≠ ((e.2 : ℕ) : ℤ) :=
            fun h => h2 (Fin.ext (by exact_mod_cast h))
          simp only [h1, h1', h2, h2', if_false]; exact ih
theorem mem_h_iff {N : ℕ} (h : Finset (Fin N)) (hc : h.card ≤ 2) (x : Fin N) :
    x ∈ h ↔ ((x : ℕ) : ℤ) = hc1 N h ∨ ((x : ℕ) : ℤ) = hc2 N h := by
  have hxN : ((x : ℕ) : ℤ) ≠ N := by have := x.isLt; omega
  unfold hc1 hc2
  by_cases hn : h.Nonempty
  · rw [dif_pos hn]
    by_cases h2 : 2 ≤ h.card
    · rw [dif_pos ⟨hn, h2⟩]
      constructor
      · intro hx
        by_contra hne
        push Not at hne
        have a1 : h.min' hn ≠ x := fun e => hne.1 (by rw [e])
        have a2 : h.max' hn ≠ x := fun e => hne.2 (by rw [e])
        have a3 : h.min' hn ≠ h.max' hn := by
          intro e
          have := Finset.min'_lt_max'_of_card h (by omega)
          rw [e] at this; exact lt_irrefl _ this
        have hsub : ({h.min' hn, h.max' hn, x} : Finset (Fin N)) ⊆ h := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Finset.min'_mem _ _
          · exact Finset.max'_mem _ _
          · exact hx
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [a1, a3]),
          Finset.card_insert_of_notMem (by simp [a2]), Finset.card_singleton] at this
        omega
      · rintro (e | e)
        · have : x = h.min' hn := Fin.ext (by exact_mod_cast e)
          rw [this]; exact Finset.min'_mem _ _
        · have : x = h.max' hn := Fin.ext (by exact_mod_cast e)
          rw [this]; exact Finset.max'_mem _ _
    · rw [dif_neg (fun hh => h2 hh.2)]
      have h1 : h.card = 1 := by
        have := Finset.card_pos.2 hn; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      simp only [Finset.mem_singleton, Finset.min'_singleton]
      constructor
      · intro e; left; rw [e]
      · rintro (e | e)
        · exact Fin.ext (by exact_mod_cast e)
        · exact absurd e hxN
  · rw [dif_neg hn, dif_neg (fun hh => hn hh.1)]
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    subst hn
    simp [hxN]
theorem foldl_max_props (l : List ℤ) : ∀ b : ℤ, b ≤ l.foldl max b ∧ (∀ a ∈ l, a ≤ l.foldl max b) ∧
    (l.foldl max b = b ∨ l.foldl max b ∈ l) := by
  induction l with
  | nil => intro b; simp
  | cons c l ih =>
    intro b
    obtain ⟨h1, h2, h3⟩ := ih (max b c)
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact le_trans (le_max_right _ _) h1
      · exact h2 a ha
    · simp only [List.foldl_cons, List.mem_cons]
      rcases h3 with h3 | h3
      · rw [h3]
        rcases le_total b c with h | h
        · right; left; exact max_eq_right h
        · left; exact max_eq_left h
      · right; right; exact h3
theorem maxRank_props {N : ℕ} (f : Fin N → ℤ) :
    -1 ≤ maxRank f ∧ (∀ x, f x ≤ maxRank f) ∧ (maxRank f = -1 ∨ ∃ x, f x = maxRank f) := by
  classical
  obtain ⟨h1, h2, h3⟩ := foldl_max_props (attained f).toList (-1)
  unfold maxRank
  refine ⟨h1, fun x => h2 _ ?_, ?_⟩
  · rw [Finset.mem_toList]; unfold attained; exact Finset.mem_image_of_mem f (Finset.mem_univ x)
  · rcases h3 with h3 | h3
    · left; exact h3
    · right
      rw [Finset.mem_toList] at h3
      unfold attained at h3
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h3
      exact ⟨x, hx⟩
theorem maxRank_eq {N : ℕ} (f : Fin N → ℤ) (c : ℤ) (h1 : -1 ≤ c) (h2 : ∀ x, f x ≤ c)
    (h3 : c = -1 ∨ ∃ x, f x = c) : maxRank f = c := by
  obtain ⟨g1, g2, g3⟩ := maxRank_props f
  apply le_antisymm
  · rcases g3 with g3 | ⟨x, hx⟩
    · rw [g3]; exact h1
    · rw [← hx]; exact h2 x
  · rcases h3 with h3 | ⟨x, hx⟩
    · rw [h3]; exact g1
    · rw [← hx]; exact g2 x
end KBw
end WSR
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
theorem Ends.seqE {s rest : Stmt} {σ σ1 : State} {c T : ℕ} {Q : State → Prop}
    (h1 : Ends lim P d s σ c (· = σ1)) (hc : c ≤ T) (h2 : Ends lim P d rest σ1 (T - c) Q) :
    Ends lim P d (.seq s rest) σ T Q :=
  Ends.seqB hc (Ends.mono h1 le_rfl (fun σ' e => e ▸ h2))
abbrev eDIS : Expr := v 0 *' k 12 +' k 8
abbrev eDA : Expr := v 0 *' k 13 +' k 8
abbrev eDB : Expr := v 0 *' k 14 +' k 8
abbrev eDK : Expr := v 0 *' k 15 +' k 8
abbrev eTOP : Expr := v 0 *' k 4 +' k 16
theorem DIS_eq (N : ℕ) : DIS N = N * 12 + 8 := by unfold DIS BASE; omega
theorem DA_eq (N : ℕ) : DA N = N * 13 + 8 := by unfold DA BASE; omega
theorem DB_eq (N : ℕ) : DB N = N * 14 + 8 := by unfold DB BASE; omega
theorem DK_eq (N : ℕ) : DK N = N * 15 + 8 := by unfold DK BASE; omega
def isAS (t xl : ℕ) : Stmt :=
  .ite (v 1 =' k 1) (.set t (M (eDIS +' v xl))) (.set t (k 1 -' M (eDIS +' v xl)))
def aS (t xl : ℕ) : Stmt :=
  .ite (v 1 =' k 1) (.set t (M (eDA +' v xl))) (.set t (M (eDB +' v xl)))
def bS (t xl : ℕ) : Stmt :=
  .ite (v 1 =' k 1) (.set t (M (eDB +' v xl))) (.set t (M (eDA +' v xl)))
structure LdH (lim : Limits) (N : ℕ) (D : Instance ℤ N) (s : BatchState N) (σ : State) : Prop where
  w : (100 * (N : ℤ) + 100) ≤ lim.word
  sp : 100 * N + 100 ≤ lim.space
  arr : DenseArr σ.mem N D
  l0 : σ.loc 0 = N
  l1 : σ.loc 1 = if s.orientA then 1 else 0
theorem orient_cond {N : ℕ} (s : BatchState N) : ((if s.orientA then (1 : ℤ) else 0) = 1) ↔ s.orientA = true := by
  cases s.orientA <;> simp
theorem isAS_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {σ : State} (H : LdH lim N D s σ)
    (t xl : ℕ) (x : Fin N) (hx : σ.loc xl = ((x : ℕ) : ℤ)) :
    Ends lim P d (isAS t xl) σ 20
      (· = σ.setv t (if (localInstance D s).isA x then 1 else 0)) := by
  have hm := (H.arr x).1
  rw [DIS_eq] at hm
  have hxN := x.isLt
  have hw := H.w; have hs := H.sp
  have hA : ((N : ℤ) * 12 + 8 + ((x : ℕ) : ℤ)).toNat = N * 12 + 8 + x := by omega
  unfold isAS
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, H.l1, Nat.cast_one] at hc
    have ho := (orient_cond s).1 hc
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, H.l0, hx, Limits.Addr, abs_le, Nat.cast_ofNat]
      constructorm* _ ∧ _, True <;> omega
    · simp only [Expr.val, Op.eval, H.l0, hx, Nat.cast_ofNat, hA, hm, loc_isA, ho, if_true]
  · intro hc
    simp only [Cond.Holds, Expr.val, H.l1, Nat.cast_one] at hc
    have ho : s.orientA = false := by
      cases h : s.orientA
      · rfl
      · exact absurd ((orient_cond s).2 h) hc
    have hv : σ.mem (N * 12 + 8 + x) = 0 ∨ σ.mem (N * 12 + 8 + x) = 1 := by
      rw [hm]; split <;> simp
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, H.l0, hx, Limits.Addr, abs_le, Nat.cast_ofNat, hA]
      constructorm* _ ∧ _, True <;> omega
    · simp only [Expr.val, Op.eval, H.l0, hx, Nat.cast_ofNat, hA, hm, loc_isA, ho]
      cases D.isA x <;> simp
theorem aS_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {σ : State} (H : LdH lim N D s σ)
    (t xl : ℕ) (x : Fin N) (hx : σ.loc xl = ((x : ℕ) : ℤ)) :
    Ends lim P d (aS t xl) σ 20 (· = σ.setv t ((localInstance D s).a x)) := by
  have hma := (H.arr x).2.1
  have hmb := (H.arr x).2.2.1
  rw [DA_eq] at hma; rw [DB_eq] at hmb
  have hxN := x.isLt
  have hw := H.w; have hs := H.sp
  have hA : ((N : ℤ) * 13 + 8 + ((x : ℕ) : ℤ)).toNat = N * 13 + 8 + x := by omega
  have hB : ((N : ℤ) * 14 + 8 + ((x : ℕ) : ℤ)).toNat = N * 14 + 8 + x := by omega
  unfold aS
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, H.l1, Nat.cast_one] at hc
    have ho := (orient_cond s).1 hc
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, H.l0, hx, Limits.Addr, abs_le, Nat.cast_ofNat]
      constructorm* _ ∧ _, True <;> omega
    · simp only [Expr.val, Op.eval, H.l0, hx, Nat.cast_ofNat, hA, hma, loc_a, ho, if_true]
  · intro hc
    simp only [Cond.Holds, Expr.val, H.l1, Nat.cast_one] at hc
    have ho : s.orientA = false := by
      cases h : s.orientA
      · rfl
      · exact absurd ((orient_cond s).2 h) hc
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, H.l0, hx, Limits.Addr, abs_le, Nat.cast_ofNat]
      constructorm* _ ∧ _, True <;> omega
    · simp only [Expr.val, Op.eval, H.l0, hx, Nat.cast_ofNat, hB, hmb, loc_a, ho]
      simp
theorem bS_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {σ : State} (H : LdH lim N D s σ)
    (t xl : ℕ) (x : Fin N) (hx : σ.loc xl = ((x : ℕ) : ℤ)) :
    Ends lim P d (bS t xl) σ 20 (· = σ.setv t ((localInstance D s).b x)) := by
  have hma := (H.arr x).2.1
  have hmb := (H.arr x).2.2.1
  rw [DA_eq] at hma; rw [DB_eq] at hmb
  have hxN := x.isLt
  have hw := H.w; have hs := H.sp
  have hA : ((N : ℤ) * 13 + 8 + ((x : ℕ) : ℤ)).toNat = N * 13 + 8 + x := by omega
  have hB : ((N : ℤ) * 14 + 8 + ((x : ℕ) : ℤ)).toNat = N * 14 + 8 + x := by omega
  unfold bS
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, H.l1, Nat.cast_one] at hc
    have ho := (orient_cond s).1 hc
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, H.l0, hx, Limits.Addr, abs_le, Nat.cast_ofNat]
      constructorm* _ ∧ _, True <;> omega
    · simp only [Expr.val, Op.eval, H.l0, hx, Nat.cast_ofNat, hB, hmb, loc_b, ho, if_true]
  · intro hc
    simp only [Cond.Holds, Expr.val, H.l1, Nat.cast_one] at hc
    have ho : s.orientA = false := by
      cases h : s.orientA
      · rfl
      · exact absurd ((orient_cond s).2 h) hc
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, H.l0, hx, Limits.Addr, abs_le, Nat.cast_ofNat]
      constructorm* _ ∧ _, True <;> omega
    · simp only [Expr.val, Op.eval, H.l0, hx, Nat.cast_ofNat, hA, hma, loc_b, ho]
      simp
def anyP (t xl : ℕ) : List (ℕ × ℕ) → Stmt
  | [] => .set t (k 0)
  | p :: ps => .ite (v xl =' v p.1) (.set t (k 1)) (.ite (v xl =' v p.2) (.set t (k 1)) (anyP t xl ps))
def mateS (t xl : ℕ) : List (ℕ × ℕ) → Stmt
  | [] => .set t (v xl)
  | p :: ps => .ite (v xl =' v p.1) (.set t (v p.2)) (.ite (v xl =' v p.2) (.set t (v p.1)) (mateS t xl ps))
def locPairs (σ : State) (ps : List (ℕ × ℕ)) : List (ℤ × ℤ) := ps.map fun p => (σ.loc p.1, σ.loc p.2)
theorem anyP_ok (hw : (2 : ℤ) ≤ lim.word) (t xl : ℕ) (ps : List (ℕ × ℕ)) (σ : State) :
    Ends lim P d (anyP t xl ps) σ (8 * ps.length + 2)
      (· = σ.setv t (if anyZ (σ.loc xl) (locPairs σ ps) then 1 else 0)) := by
  induction ps with
  | nil =>
    refine Ends.setL (by simp <;> omega) (by simp <;> omega) ?_
    simp [anyP, anyZ, locPairs]
  | cons p ps ih =>
    simp only [anyP]
    refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val] at hc
      refine Ends.setL (by simp <;> omega) (by simp <;> omega) ?_
      simp [anyZ, locPairs, hc]
    · intro hc
      simp only [Cond.Holds, Expr.val] at hc
      refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
      · intro hc'
        simp only [Cond.Holds, Expr.val] at hc'
        refine Ends.setL (by simp <;> omega) (by simp <;> omega) ?_
        simp [anyZ, locPairs, hc']
      · intro hc'
        simp only [Cond.Holds, Expr.val] at hc'
        refine Ends.mono ih (by simp <;> omega) ?_
        intro σ' e
        rw [e]
        simp only [anyZ, locPairs, List.map_cons, hc, hc', decide_false, Bool.false_or]; rfl
theorem mateS_ok (t xl : ℕ) (ps : List (ℕ × ℕ)) (σ : State) :
    Ends lim P d (mateS t xl ps) σ (8 * ps.length + 2)
      (· = σ.setv t (mateZ (σ.loc xl) (locPairs σ ps))) := by
  induction ps with
  | nil =>
    refine Ends.setL (by simp) (by simp <;> omega) ?_
    simp [mateS, mateZ, locPairs]
  | cons p ps ih =>
    simp only [mateS]
    refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val] at hc
      refine Ends.setL (by simp) (by simp <;> omega) ?_
      simp [mateZ, locPairs, hc]
    · intro hc
      simp only [Cond.Holds, Expr.val] at hc
      refine Ends.iteL (by simp) (by simp <;> omega) ?_ ?_
      · intro hc'
        simp only [Cond.Holds, Expr.val] at hc'
        refine Ends.setL (by simp) (by simp <;> omega) ?_
        have hne : ¬ σ.loc p.2 = σ.loc p.1 := by rw [← hc']; exact hc
        simp [mateZ, locPairs, hc, hc', hne]
      · intro hc'
        simp only [Cond.Holds, Expr.val] at hc'
        refine Ends.mono ih (by simp <;> omega) ?_
        intro σ' e
        rw [e]
        simp only [mateZ, locPairs, List.map_cons, hc, hc', if_false]
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
structure ArgsAt (σ : State) (N : ℕ) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) : Prop where
  l0 : σ.loc 0 = N
  l1 : σ.loc 1 = if s.orientA then 1 else 0
  l2 : σ.loc 2 = s.i
  l3 : σ.loc 3 = s.j
  l4 : σ.loc 4 = s.q
  l5 : σ.loc 5 = eU N s.ea
  l6 : σ.loc 6 = eV N s.ea
  l7 : σ.loc 7 = eU N s.eb
  l8 : σ.loc 8 = eV N s.eb
  l9 : σ.loc 9 = eU N s.z
  l10 : σ.loc 10 = eV N s.z
  l11 : σ.loc 11 = hc1 N s.h
  l12 : σ.loc 12 = hc2 N s.h
  l13 : σ.loc 13 = I
  l14 : σ.loc 14 = eU N teb
  l15 : σ.loc 15 = eV N teb
  l16 : σ.loc 16 = eU N tz
  l17 : σ.loc 17 = eV N tz
  l18 : σ.loc 18 = eU N hl
  l19 : σ.loc 19 = eV N hl
  l20 : σ.loc 20 = eU N ht
  l21 : σ.loc 21 = eV N ht
  l22 : σ.loc 22 = q2
section
variable {N : ℕ} {s : BatchState N} {I : ℤ} {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ}
theorem ArgsAt.frame (extra : List ℤ) (mem : ℕ → ℤ) :
    ArgsAt ⟨frame (chkArgs N s I teb tz hl ht q2 ++ extra), mem⟩ N s I teb tz hl ht q2 := by
  constructor <;> simp [frame, chkArgs]
theorem ArgsAt.setv {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) (t : ℕ) (ht' : 23 ≤ t) (a : ℤ) :
    ArgsAt (σ.setv t a) N s I teb tz hl ht q2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  constructor <;> simp only [State.setv_loc] <;> rw [Function.update_of_ne (by omega)] <;> assumption
theorem ArgsAt.setm {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) (a : ℕ) (e : ℤ) :
    ArgsAt (σ.setm a e) N s I teb tz hl ht q2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  constructor <;> assumption
theorem ArgsAt.withMem {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) (m : ℕ → ℤ) :
    ArgsAt ⟨σ.loc, m⟩ N s I teb tz hl ht q2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  constructor <;> assumption
end
def argE (n : ℕ) : List Expr := (List.range n).map fun t => v t
theorem argE_safe (lim : Limits) (σ : State) (n : ℕ) : ∀ e ∈ argE n, e.Safe lim σ := by
  intro e he
  simp only [argE, List.mem_map] at he
  obtain ⟨t, -, rfl⟩ := he
  simp
theorem argE_val (σ : State) (n : ℕ) : (argE n).map (·.val σ) = (List.range n).map σ.loc := by
  simp [argE, Function.comp_def]
theorem argE_cost (n : ℕ) : ((argE n).map Expr.cost).sum = n := by
  simp [argE, Function.comp_def]
theorem argsList {N : ℕ} {s : BatchState N} {I : ℤ} {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ}
    {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) (x : ℤ) (hx : σ.loc 23 = x) :
    (List.range 24).map σ.loc = chkArgs N s I teb tz hl ht q2 ++ [x] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  simp [List.range_succ, chkArgs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, hx]
theorem argsList23 {N : ℕ} {s : BatchState N} {I : ℤ} {teb tz hl ht : Option (ActualEdge N)}
    {q2 : ℕ} {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) :
    (List.range 23).map σ.loc = chkArgs N s I teb tz hl ht q2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  simp [List.range_succ, chkArgs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22]
def slotPairs : List (ℕ × ℕ) := [(5, 6), (7, 8), (9, 10), (14, 15), (16, 17), (18, 19), (20, 21)]
theorem slotPairs_val {N : ℕ} {s : BatchState N} {I : ℤ} {teb tz hl ht : Option (ActualEdge N)}
    {q2 : ℕ} {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) :
    locPairs σ slotPairs = pairsOf N (slots s teb tz hl ht) := by
  simp [locPairs, slotPairs, pairsOf, slots, h.l5, h.l6, h.l7, h.l8, h.l9, h.l10, h.l14, h.l15,
    h.l16, h.l17, h.l18, h.l19, h.l20, h.l21]
theorem hPairs_val {N : ℕ} {s : BatchState N} {I : ℤ} {teb tz hl ht : Option (ActualEdge N)}
    {q2 : ℕ} {σ : State} (h : ArgsAt σ N s I teb tz hl ht q2) :
    locPairs σ [(11, 12)] = [(hc1 N s.h, hc2 N s.h)] := by
  simp [locPairs, h.l11, h.l12]
def treeV (b isA i fa fb j I hh : ℤ) : ℤ :=
  if b = 1 then 3 else if isA = 1 then
    (if i < fa then (if fb = j then 4 else if fa < I then (if j < fb then 0 else 3) else 3) else 3)
  else (if i < fa then (if fb = j then (if hh = 1 then 3 else 2) else
    if fa < I then (if j < fb then 1 else 3) else 3) else 3)
def clsTree : Stmt :=
  .ite (v 27 =' k 1) (.set 0 (k 3))
   (.ite (v 24 =' k 1)
     (.ite (v 2 <' v 25)
        (.ite (v 26 =' v 3) (.set 0 (k 4))
          (.ite (v 25 <' v 13) (.ite (v 3 <' v 26) (.set 0 (k 0)) (.set 0 (k 3))) (.set 0 (k 3))))
        (.set 0 (k 3)))
     (.ite (v 2 <' v 25)
        (.ite (v 26 =' v 3) (.ite (v 28 =' k 1) (.set 0 (k 3)) (.set 0 (k 2)))
          (.ite (v 25 <' v 13) (.ite (v 3 <' v 26) (.set 0 (k 1)) (.set 0 (k 3))) (.set 0 (k 3))))
        (.set 0 (k 3))))
theorem clsTree_ok (σ : State) (hw : (4 : ℤ) ≤ lim.word) :
    Ends lim P d clsTree σ 60 (· = σ.setv 0 (treeV (σ.loc 27) (σ.loc 24) (σ.loc 2) (σ.loc 25)
      (σ.loc 26) (σ.loc 3) (σ.loc 13) (σ.loc 28))) := by
  unfold clsTree
  repeat' (first
    | refine Ends.iteL (by simp <;> omega) (by simp <;> omega) (fun hc => ?_) (fun hc => ?_)
    | refine Ends.setL (by simp <;> omega) (by simp <;> omega) ?_)
  all_goals
    congr 1
    unfold treeV
    simp only [Cond.Holds, Expr.val, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at *
    split_ifs <;> first | rfl | omega
noncomputable def clsCode {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (L : List (Option (ActualEdge N))) (x : Fin N) : ℤ :=
  if inVB L x = true then 3 else if F.isA x = true then
    (if s.i < F.a x then (if F.b x = s.j then 4 else if F.a x < I then
      (if s.j < F.b x then 0 else 3) else 3) else 3)
  else (if s.i < F.a x then (if F.b x = s.j then (if x ∈ s.h then 3 else 2) else
    if F.a x < I then (if s.j < F.b x then 1 else 3) else 3) else 3)
def slotsZ : List (ℕ × ℕ) := slotPairs
def clsBody : Stmt :=
  isAS 24 23 ;; aS 25 23 ;; bS 26 23 ;; anyP 27 23 slotPairs ;; anyP 28 23 [(11, 12)] ;; clsTree
theorem cls_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hc : s.h.card ≤ 2)
    (hA : ArgsAt σ N s I teb tz hl ht q2) (x : Fin N) (hx : σ.loc 23 = ((x : ℕ) : ℤ)) :
    Ends lim P d clsBody σ 300 (fun σ' => σ'.loc 0 =
      clsCode (localInstance D s) s I (slots s teb tz hl ht) x ∧ σ'.mem = σ.mem) := by
  have H : LdH lim N D s σ := ⟨hw, hsp, hD, hA.l0, hA.l1⟩
  unfold clsBody
  refine Ends.seqE (isAS_ok H 24 23 x hx) (by norm_num) ?_
  set σ1 := σ.setv 24 _ with hσ1
  have H1 : LdH lim N D s σ1 := ⟨hw, hsp, hD, by simp [σ1, hA.l0], by simp [σ1, hA.l1]⟩
  have hx1 : σ1.loc 23 = x := by simp [σ1, hx]
  refine Ends.seqE (aS_ok H1 25 23 x hx1) (by norm_num) ?_
  set σ2 := σ1.setv 25 _ with hσ2
  have H2 : LdH lim N D s σ2 := ⟨hw, hsp, hD, by simp [σ2, σ1, hA.l0], by simp [σ2, σ1, hA.l1]⟩
  have hx2 : σ2.loc 23 = x := by simp [σ2, hx1]
  refine Ends.seqE (bS_ok H2 26 23 x hx2) (by norm_num) ?_
  set σ3 := σ2.setv 26 _ with hσ3
  have hA3 : ArgsAt σ3 N s I teb tz hl ht q2 := ((hA.setv 24 (by norm_num) _).setv 25 (by norm_num) _).setv 26 (by norm_num) _
  refine Ends.seqE (anyP_ok (by omega) 27 23 slotPairs σ3) (by simp [slotPairs]) ?_
  set σ4 := σ3.setv 27 _ with hσ4
  have hA4 : ArgsAt σ4 N s I teb tz hl ht q2 := hA3.setv 27 (by norm_num) _
  refine Ends.seqE (anyP_ok (by omega) 28 23 [(11, 12)] σ4) (by simp [slotPairs]) ?_
  set σ5 := σ4.setv 28 _ with hσ5
  refine Ends.mono (clsTree_ok σ5 (by omega)) (by simp [slotPairs]) ?_
  intro σ' e
  subst e
  refine ⟨?_, by simp [σ5, σ4, σ3, σ2, σ1]⟩
  have e3 : σ3.loc 23 = x := by simp [σ3, hx2]
  have e4 : σ4.loc 23 = x := by simp [σ4, e3]
  have hv27 : σ5.loc 27 = if inVB (slots s teb tz hl ht) x then 1 else 0 := by
    simp only [σ5, σ4, State.setv_loc, Function.update_apply]
    simp only [show (27 : ℕ) ≠ 28 by norm_num, if_false, if_true, e3, slotPairs_val hA3,
      anyZ_inVB]
  have hv28 : σ5.loc 28 = if x ∈ s.h then 1 else 0 := by
    simp only [σ5, State.setv_loc, Function.update_apply, if_true, e4, hPairs_val hA4]
    have := mem_h_iff s.h hc x
    by_cases hm : x ∈ s.h
    · simp only [hm, true_iff] at this; simp [anyZ, hm, this]
    · simp only [hm, false_iff, not_or] at this; simp [anyZ, hm, this.1, this.2]
  have hv24 : σ5.loc 24 = if (localInstance D s).isA x then 1 else 0 := by
    simp [σ5, σ4, σ3, σ2, σ1]
  have hv25 : σ5.loc 25 = (localInstance D s).a x := by simp [σ5, σ4, σ3, σ2, σ1]
  have hv26 : σ5.loc 26 = (localInstance D s).b x := by simp [σ5, σ4, σ3, σ2, σ1]
  have hv2 : σ5.loc 2 = s.i := by simp [σ5, σ4, σ3, σ2, σ1, hA.l2]
  have hv3 : σ5.loc 3 = s.j := by simp [σ5, σ4, σ3, σ2, σ1, hA.l3]
  have hv13 : σ5.loc 13 = I := by simp [σ5, σ4, σ3, σ2, σ1, hA.l13]
  simp only [State.setv_loc, Function.update_self]
  rw [hv27, hv28, hv24, hv25, hv26, hv2, hv3, hv13]
  unfold treeV clsCode
  by_cases h1 : inVB (slots s teb tz hl ht) x = true
  · simp [h1]
  · by_cases h2 : (localInstance D s).isA x = true
    · simp [h1, h2]
    · simp [h1, h2]
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
def kcInit : Stmt :=
  .ite (M (eDK +' v 23) =' eTOP) (.set 30 (v 13))
    (.ite (M (eDK +' v 23) <' v 13) (.set 30 (M (eDK +' v 23))) (.set 30 (v 13)))
def kcLd : Stmt := .ite (v 34 =' k 1) (aS 35 23 ;; aS 36 33) (bS 35 23 ;; bS 36 33)
def kcMin : Stmt := aS 37 31 ;; .ite (v 37 <' v 30) (.set 30 (v 37)) .skip
def kcStep : Stmt :=
  anyP 32 31 slotPairs ;;
  .ite (v 32 =' k 1)
    (mateS 33 31 slotPairs ;; isAS 34 31 ;; kcLd ;; .ite (v 35 <' v 36) kcMin .skip)
    .skip
def kcapBody : Stmt := kcInit ;; forL 31 (k 0) (v 0) kcStep ;; .set 0 (v 30)
section
variable {N : ℕ}
def kstep (F : Instance ℤ N) (L : List (Option (ActualEdge N))) (w : Fin N) (c : ℤ) (f : Fin N) : ℤ :=
  if inVB L f = true ∧ F.r f w < QL F L f then min c (F.a f) else c
theorem finRange_take_succ (j : ℕ) (hj : j < N) :
    (List.finRange N).take (j + 1) = (List.finRange N).take j ++ [⟨j, hj⟩] := by
  rw [List.take_add_one]
  congr
  rw [List.getElem?_eq_getElem (by simp [hj])]
  simp
end
theorem kcLd_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {σ : State} (H : LdH lim N D s σ)
    (w f : Fin N) (h23 : σ.loc 23 = ((w : ℕ) : ℤ)) (h33 : σ.loc 33 = ((f : ℕ) : ℤ))
    (iA : Bool) (h34 : σ.loc 34 = if iA then 1 else 0) :
    Ends lim P d kcLd σ 50 (· = (σ.setv 35 (if iA then (localInstance D s).a w else
      (localInstance D s).b w)).setv 36 (if iA then (localInstance D s).a f else
      (localInstance D s).b f)) := by
  unfold kcLd
  have hw := H.w
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, h34, Nat.cast_one] at hc
    have hi : iA = true := by cases iA <;> simp_all
    subst hi
    refine Ends.seqE (aS_ok H 35 23 w h23) (by norm_num) ?_
    have H' : LdH lim N D s (σ.setv 35 ((localInstance D s).a w)) :=
      ⟨H.w, H.sp, H.arr, by simp [H.l0], by simp [H.l1]⟩
    refine Ends.mono (aS_ok H' 36 33 f (by simp [h33])) (by norm_num) ?_
    intro σ' e; rw [e]; simp
  · intro hc
    simp only [Cond.Holds, Expr.val, h34, Nat.cast_one] at hc
    have hi : iA = false := by cases iA <;> simp_all
    subst hi
    refine Ends.seqE (bS_ok H 35 23 w h23) (by norm_num) ?_
    have H' : LdH lim N D s (σ.setv 35 ((localInstance D s).b w)) :=
      ⟨H.w, H.sp, H.arr, by simp [H.l0], by simp [H.l1]⟩
    refine Ends.mono (bS_ok H' 36 33 f (by simp [h33])) (by norm_num) ?_
    intro σ' e; rw [e]; simp
theorem kcMin_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {σ : State} (H : LdH lim N D s σ)
    (f : Fin N) (h31 : σ.loc 31 = ((f : ℕ) : ℤ)) :
    Ends lim P d kcMin σ 40 (fun σ' => σ'.mem = σ.mem ∧
      σ'.loc 30 = min (σ.loc 30) ((localInstance D s).a f) ∧
      ∀ t, t ≠ 30 → t ≠ 37 → σ'.loc t = σ.loc t) := by
  unfold kcMin
  refine Ends.seqE (aS_ok H 37 31 f h31) (by norm_num) ?_
  refine Ends.iteL (by simp) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (30 : ℕ) ≠ 37 by norm_num)] at hc
    refine Ends.setL (by simp) (by simp) ?_
    refine ⟨by simp, ?_, ?_⟩
    · simp [min_eq_right hc.le]
    · intro t h1 h2; simp [Function.update_apply, h1, h2]
  · intro hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (30 : ℕ) ≠ 37 by norm_num)] at hc
    refine Ends.skip' ⟨by simp, ?_, ?_⟩
    · simp [min_eq_left (not_lt.1 hc)]
    · intro t h1 h2; simp [Function.update_apply, h2]
structure StepPost {N : ℕ} (σ σ' : State) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) (c : ℤ) : Prop where
  mem : σ'.mem = σ.mem
  args : ArgsAt σ' N s I teb tz hl ht q2
  l23 : σ'.loc 23 = σ.loc 23
  l31 : σ'.loc 31 = σ.loc 31
  l30 : σ'.loc 30 = c
theorem kcStep_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hA : ArgsAt σ N s I teb tz hl ht q2) (w f : Fin N)
    (h23 : σ.loc 23 = ((w : ℕ) : ℤ)) (h31 : σ.loc 31 = ((f : ℕ) : ℤ)) :
    Ends lim P d kcStep σ 300 (fun σ' => StepPost σ σ' s I teb tz hl ht q2
      (kstep (localInstance D s) (slots s teb tz hl ht) w (σ.loc 30) f)) := by
  unfold kcStep
  refine Ends.seqE (anyP_ok (by omega) 32 31 slotPairs σ) (by simp [slotPairs]) ?_
  set σ1 := σ.setv 32 _ with hσ1
  have hA1 : ArgsAt σ1 N s I teb tz hl ht q2 := hA.setv 32 (by norm_num) _
  have hin : σ1.loc 32 = if inVB (slots s teb tz hl ht) f then 1 else 0 := by
    simp [σ1, h31, slotPairs_val hA, anyZ_inVB]
  refine Ends.iteL (by simp; omega) (by simp [slotPairs]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, hin, Nat.cast_one] at hc
    have hvb : inVB (slots s teb tz hl ht) f = true := by
      by_contra h; simp [h] at hc
    refine Ends.seqE (mateS_ok 33 31 slotPairs σ1) (by simp [slotPairs]) ?_
    set σ2 := σ1.setv 33 _ with hσ2
    have hA2 : ArgsAt σ2 N s I teb tz hl ht q2 := hA1.setv 33 (by norm_num) _
    have hmate : σ2.loc 33 = ((mateL (slots s teb tz hl ht) f : ℕ) : ℤ) := by
      have e31 : σ1.loc 31 = ((f : ℕ) : ℤ) := by simp [σ1, h31]
      have : σ2.loc 33 = mateZ (σ1.loc 31) (locPairs σ1 slotPairs) := by simp [σ2]
      rw [this, slotPairs_val hA1, e31, mateZ_mateL]
    have H2 : LdH lim N D s σ2 := ⟨hw, hsp, hD, hA2.l0, hA2.l1⟩
    refine Ends.seqE (isAS_ok H2 34 31 f (by simp [σ2, σ1, h31])) (by simp [slotPairs]) ?_
    set σ3 := σ2.setv 34 _ with hσ3
    have H3 : LdH lim N D s σ3 := ⟨hw, hsp, hD, by simp [σ3, hA2.l0], by simp [σ3, hA2.l1]⟩
    refine Ends.seqE (kcLd_ok H3 w (mateL (slots s teb tz hl ht) f)
      (by simp [σ3, σ2, σ1, h23]) (by simp [σ3, hmate]) ((localInstance D s).isA f)
      (by simp [σ3])) (by simp [slotPairs]) ?_
    set σ4 := (σ3.setv 35 _).setv 36 _ with hσ4
    have hA4 : ArgsAt σ4 N s I teb tz hl ht q2 :=
      ((((hA2.setv 34 (by norm_num) _)).setv 35 (by norm_num) _).setv 36 (by norm_num) _)
    have H4 : LdH lim N D s σ4 := ⟨hw, hsp, hD, hA4.l0, hA4.l1⟩
    have e35 : σ4.loc 35 = (localInstance D s).r f w := by
      simp [σ4, Instance.r]
    have e36 : σ4.loc 36 = QL (localInstance D s) (slots s teb tz hl ht) f := by
      simp [σ4, QL, Instance.r]
    have e30 : σ4.loc 30 = σ.loc 30 := by simp [σ4, σ3, σ2, σ1]
    have e31 : σ4.loc 31 = ((f : ℕ) : ℤ) := by simp [σ4, σ3, σ2, σ1, h31]
    have e23 : σ4.loc 23 = σ.loc 23 := by simp [σ4, σ3, σ2, σ1]
    refine Ends.iteL (by simp) (by simp [slotPairs]) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, e35, e36] at hc2
      refine Ends.mono (kcMin_ok H4 f e31) (by simp [slotPairs]) ?_
      rintro σ' ⟨hm, h30, hrest⟩
      refine ⟨by simp [hm, σ4, σ3, σ2, σ1], ?_, ?_, ?_, ?_⟩
      · have := hA4.withMem σ'.mem
        constructor <;> rw [hrest _ (by norm_num) (by norm_num)] <;>
          first | exact hA4.l0 | exact hA4.l1 | exact hA4.l2 | exact hA4.l3 | exact hA4.l4 |
            exact hA4.l5 | exact hA4.l6 | exact hA4.l7 | exact hA4.l8 | exact hA4.l9 |
            exact hA4.l10 | exact hA4.l11 | exact hA4.l12 | exact hA4.l13 | exact hA4.l14 |
            exact hA4.l15 | exact hA4.l16 | exact hA4.l17 | exact hA4.l18 | exact hA4.l19 |
            exact hA4.l20 | exact hA4.l21 | exact hA4.l22
      · rw [hrest _ (by norm_num) (by norm_num), e23]
      · rw [hrest _ (by norm_num) (by norm_num), e31, h31]
      · rw [h30, e30]; unfold kstep; simp [hvb, hc2]
    · intro hc2
      simp only [Cond.Holds, Expr.val, e35, e36] at hc2
      refine Ends.skip' ⟨by simp [σ4, σ3, σ2, σ1], hA4, e23, by rw [e31, h31], ?_⟩
      rw [e30]; unfold kstep; simp [hc2]
  · intro hc
    simp only [Cond.Holds, Expr.val, hin, Nat.cast_one] at hc
    have hvb : inVB (slots s teb tz hl ht) f = false := by
      by_contra h; simp at h; simp [h] at hc
    refine Ends.skip' ⟨by simp [σ1], hA1, by simp [σ1], by simp [σ1], ?_⟩
    simp [σ1]; unfold kstep; simp [hvb]
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
theorem kcInit_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hWF : DenseWF N D) (hA : ArgsAt σ N s I teb tz hl ht q2) (w : Fin N)
    (h23 : σ.loc 23 = ((w : ℕ) : ℤ)) :
    Ends lim P d kcInit σ 60 (· = σ.setv 30 (min I (((localInstance D s).κ w).untopD I))) := by
  have hk := (hD w).2.2.2
  rw [DK_eq] at hk
  have hwN := w.isLt
  have hA0 := hA.l0
  have hAd : ((N : ℤ) * 15 + 8 + ((w : ℕ) : ℤ)).toNat = N * 15 + 8 + w := by omega
  rw [loc_κ']
  unfold kcInit
  refine Ends.iteL ?_ (by simp) ?_ ?_
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, hA0, h23, Limits.Addr, abs_le,
      Nat.cast_ofNat]
    constructorm* _ ∧ _, True <;> omega
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, hA0, h23, Nat.cast_ofNat, hAd, hk] at hc
    have htop : D.κ w = ⊤ := by
      cases h : D.κ w with
      | top => rfl
      | coe c =>
        rw [h] at hc
        have := hWF.2.2.2 w c h
        simp [capCode] at hc
        omega
    refine Ends.setL (by simp) (by simp) ?_
    simp [htop, hA.l13]
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, hA0, h23, Nat.cast_ofNat, hAd, hk] at hc
    obtain ⟨c, hcw⟩ : ∃ c : ℤ, D.κ w = (c : WithTop ℤ) := by
      cases h : D.κ w with
      | top =>
        exfalso; apply hc; rw [h]; simp [capCode, TOPV]; ring
      | coe c => exact ⟨c, rfl⟩
    have hcb := hWF.2.2.2 w c hcw
    have hcap : capCode N (D.κ w) = c := by simp [capCode, hcw]
    refine Ends.iteL ?_ (by simp) ?_ ?_
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, hA0, h23, Limits.Addr, abs_le,
        Nat.cast_ofNat]
      constructorm* _ ∧ _, True <;> omega
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, hA0, h23, Nat.cast_ofNat, hAd, hk, hcap,
        hA.l13] at hc2
      refine Ends.setL ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, hA0, h23, Limits.Addr, abs_le, Nat.cast_ofNat]
        constructorm* _ ∧ _, True <;> omega
      · simp [hA0, h23, hAd, hk, hcap, hcw, capCode, min_eq_right hc2.le]
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, hA0, h23, Nat.cast_ofNat, hAd, hk, hcap,
        hA.l13] at hc2
      refine Ends.setL (by simp) (by simp) ?_
      simp [hcw, hA.l13, min_eq_left (not_lt.1 hc2)]
def KcInv {N : ℕ} (D : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) (w : Fin N) (c0 : ℤ) (mem : ℕ → ℤ)
    (j : ℕ) (σ : State) : Prop :=
  ArgsAt σ N s I teb tz hl ht q2 ∧ σ.loc 23 = ((w : ℕ) : ℤ) ∧ σ.loc 31 = j ∧
  σ.loc 30 = ((List.finRange N).take j).foldl
    (kstep (localInstance D s) (slots s teb tz hl ht) w) c0 ∧ σ.mem = mem
theorem kcap_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hWF : DenseWF N D) (hA : ArgsAt σ N s I teb tz hl ht q2) (w : Fin N)
    (h23 : σ.loc 23 = ((w : ℕ) : ℤ)) :
    Ends lim P d kcapBody σ (400 * N + 400) (fun σ' =>
      σ'.loc 0 = kcap (localInstance D s) I (slots s teb tz hl ht) w ∧ σ'.mem = σ.mem) := by
  unfold kcapBody
  refine Ends.seqE (kcInit_ok hw hsp hD hWF hA w h23) (by omega) ?_
  set c0 := min I (((localInstance D s).κ w).untopD I) with hc0
  set σ1 := σ.setv 30 c0 with hσ1
  have hA1 : ArgsAt σ1 N s I teb tz hl ht q2 := hA.setv 30 (by norm_num) _
  refine Ends.forB 0 N 300 (KcInv D s I teb tz hl ht q2 w c0 σ.mem) (by simp; omega) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨hA1.setv 31 (by norm_num) _, by simp [σ1, h23], by simp, ?_, by simp [σ1]⟩
    simp [σ1]
  · rintro j σ' - hj ⟨hA', -, h31, -, -⟩
    exact ⟨h31, by simp, by simp [hA'.l0]⟩
  · rintro j σ' - hj ⟨hA', h23', h31, h30, hm⟩
    have hD' : DenseArr σ'.mem N D := hm ▸ hD
    refine Ends.mono (kcStep_ok hw hsp hD' hA' w ⟨j, hj⟩ h23' (by simp [h31])) le_rfl ?_
    intro σ'' hp
    refine ⟨by rw [hp.l31, h31], hp.args.setv 31 (by norm_num) _, by simp [hp.l23, h23'],
      by simp, ?_, by simp [hp.mem, hm]⟩
    simp only [State.setv_loc, Function.update_of_ne (show (30 : ℕ) ≠ 31 by norm_num), hp.l30,
      h30]
    rw [finRange_take_succ j hj, List.foldl_append]
    simp
  · simp only [forOv, Expr.cost, Nat.sub_zero]; omega
  · rintro σ' ⟨hA', -, -, h30, hm⟩
    refine Ends.setL (by simp) (by simp only [forOv, Expr.cost, Nat.sub_zero]; omega) ?_
    refine ⟨?_, by simp [hm, σ1]⟩
    simp only [State.setv_loc, Function.update_self, Expr.val, h30]
    rw [List.take_of_length_le (by simp)]
    rfl
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
abbrev eKK : Expr := v 0 *' k 28 +' k 16
abbrev eKM : Expr := v 0 *' k 31 +' k 19
abbrev eKR : Expr := v 0 *' k 34 +' k 22
abbrev eKC : Expr := v 0 *' k 37 +' k 25
theorem KK_eq (N : ℕ) : KKIND N = N * 28 + 16 := by unfold KKIND KB BASE; omega
theorem KMK_eq (N : ℕ) : KMARK N = N * 31 + 19 := by unfold KMARK KB BASE KM; omega
theorem KR_eq (N : ℕ) : KR N = N * 34 + 22 := by unfold KR KB BASE KM; omega
theorem KC_eq (N : ℕ) : KC N = N * 37 + 25 := by unfold KC KB BASE KM; omega
theorem TOPV_eq (N : ℕ) : TOPV N = (N : ℤ) * 4 + 16 := by unfold TOPV; ring
def store4 : Stmt :=
  .store (eKK +' v 38) (v 40) ;; .store (eKM +' v 38) (v 41) ;; .store (eKR +' v 38) (v 25 +' k 1) ;;
  .store (eKC +' v 38) (v 42) ;; .set 38 (v 38 +' k 1)
def PutP (mem mem' : ℕ → ℤ) (N p : ℕ) (kd mk r c : ℤ) : Prop :=
  (∀ a, a ≠ KKIND N + p → a ≠ KMARK N + p → a ≠ KR N + p → a ≠ KC N + p → mem' a = mem a) ∧
  mem' (KKIND N + p) = kd ∧ mem' (KMARK N + p) = mk ∧ mem' (KR N + p) = r ∧ mem' (KC N + p) = c
theorem store4_ok {N : ℕ} {σ : State} (hw : (100 * (N : ℤ) + 100) ≤ lim.word)
    (hsp : 100 * N + 100 ≤ lim.space) (h0 : σ.loc 0 = N) (p : ℕ) (h38 : σ.loc 38 = p)
    (hp : p < KM N) (h25 : -1 ≤ σ.loc 25 ∧ σ.loc 25 ≤ N + 2) :
    Ends lim P d store4 σ 80 (fun σ' => σ'.loc = Function.update σ.loc 38 (p + 1) ∧
      PutP σ.mem σ'.mem N p (σ.loc 40) (σ.loc 41) (σ.loc 25 + 1) (σ.loc 42)) := by
  have hpK : p < 3 * N + 3 := by unfold KM at hp; exact hp
  have a1 : ((N : ℤ) * 28 + 16 + (p : ℤ)).toNat = KKIND N + p := by rw [KK_eq]; omega
  have a2 : ((N : ℤ) * 31 + 19 + (p : ℤ)).toNat = KMARK N + p := by rw [KMK_eq]; omega
  have a3 : ((N : ℤ) * 34 + 22 + (p : ℤ)).toNat = KR N + p := by rw [KR_eq]; omega
  have a4 : ((N : ℤ) * 37 + 25 + (p : ℤ)).toNat = KC N + p := by rw [KC_eq]; omega
  have d12 : KKIND N + p ≠ KMARK N + p := by rw [KK_eq, KMK_eq]; omega
  have d13 : KKIND N + p ≠ KR N + p := by rw [KK_eq, KR_eq]; omega
  have d14 : KKIND N + p ≠ KC N + p := by rw [KK_eq, KC_eq]; omega
  have d23 : KMARK N + p ≠ KR N + p := by rw [KMK_eq, KR_eq]; omega
  have d24 : KMARK N + p ≠ KC N + p := by rw [KMK_eq, KC_eq]; omega
  have d34 : KR N + p ≠ KC N + p := by rw [KR_eq, KC_eq]; omega
  have e12 : KKIND N ≠ KMARK N := by rw [KK_eq, KMK_eq]; omega
  have e13 : KKIND N ≠ KR N := by rw [KK_eq, KR_eq]; omega
  have e14 : KKIND N ≠ KC N := by rw [KK_eq, KC_eq]; omega
  have e23 : KMARK N ≠ KR N := by rw [KMK_eq, KR_eq]; omega
  have e24 : KMARK N ≠ KC N := by rw [KMK_eq, KC_eq]; omega
  have e34 : KR N ≠ KC N := by rw [KR_eq, KC_eq]; omega
  unfold store4
  refine Ends.storeB ?_ (by simp) ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, h0, h38, abs_le, Nat.cast_ofNat]
    constructorm* _ ∧ _, True <;> omega
  · simp only [Expr.val, Op.eval, h0, h38, Limits.Addr, Nat.cast_ofNat]; constructor <;> omega
  simp only [Expr.val, Op.eval, h0, h38, Nat.cast_ofNat, a1]
  refine Ends.storeB ?_ (by simp) ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, State.setm_loc, h0, h38, abs_le, Nat.cast_ofNat]
    constructorm* _ ∧ _, True <;> omega
  · simp only [Expr.val, Op.eval, State.setm_loc, h0, h38, Limits.Addr, Nat.cast_ofNat]
    constructor <;> omega
  simp only [Expr.val, Op.eval, State.setm_loc, h0, h38, Nat.cast_ofNat, a2]
  refine Ends.storeB ?_ ?_ ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, State.setm_loc, h0, h38, abs_le, Nat.cast_ofNat]
    constructorm* _ ∧ _, True <;> omega
  · simp only [Expr.Safe, Expr.val, Op.eval, State.setm_loc, abs_le, Nat.cast_ofNat, Nat.cast_one]
    constructorm* _ ∧ _, True <;> omega
  · simp only [Expr.val, Op.eval, State.setm_loc, h0, h38, Limits.Addr, Nat.cast_ofNat]
    constructor <;> omega
  simp only [Expr.val, Op.eval, State.setm_loc, h0, h38, Nat.cast_ofNat, a3, Nat.cast_one]
  refine Ends.storeB ?_ (by simp) ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, State.setm_loc, h0, h38, abs_le, Nat.cast_ofNat]
    constructorm* _ ∧ _, True <;> omega
  · simp only [Expr.val, Op.eval, State.setm_loc, h0, h38, Limits.Addr, Nat.cast_ofNat]
    constructor <;> omega
  simp only [Expr.val, Op.eval, State.setm_loc, h0, h38, Nat.cast_ofNat, a4]
  refine Ends.setL ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, State.setm_loc, h38, abs_le, Nat.cast_ofNat,
      Nat.cast_one]
    constructorm* _ ∧ _, True <;> omega
  refine ⟨by simp [h38], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b1 b2 b3 b4
    simp [State.setm_mem, Function.update_apply, b1, b2, b3, b4]
  · simp [Function.update_apply, d12, d13, d14, e12, e13, e14]
  · simp [Function.update_apply, d23, d24, Ne.symm d12, e23, e24, Ne.symm e12]
  · simp [Function.update_apply, d34, Ne.symm d13, Ne.symm d23, e34, Ne.symm e13, Ne.symm e23]
  · simp [Function.update_apply, Ne.symm d14, Ne.symm d24, Ne.symm d34]
section
variable {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ) (L : List (Option (ActualEdge N)))
def predA (x : Fin N) : Prop := inW F s I L x ∨ inJ F s L x ∨ inD F s I L x
instance (x : Fin N) : Decidable (predA F s I L x) := by unfold predA; infer_instance
theorem cls_cases (x : Fin N) :
    (clsCode F s I L x = 3 ∧ ¬ predA F s I L x) ∨
    (clsCode F s I L x = 4 ∧ inW F s I L x ∧ F.b x = s.j) ∨
    (clsCode F s I L x = 0 ∧ inW F s I L x ∧ F.b x ≠ s.j) ∨
    (clsCode F s I L x = 2 ∧ inJ F s L x ∧ ¬ inW F s I L x) ∨
    (clsCode F s I L x = 1 ∧ inD F s I L x ∧ ¬ inW F s I L x ∧ ¬ inJ F s L x) := by
  unfold clsCode predA inW inJ inD
  rcases Bool.eq_false_or_eq_true (inVB L x) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (F.isA x) with h2 | h2 <;>
  by_cases h3 : s.i < F.a x <;> by_cases h4 : F.b x = s.j <;> by_cases h5 : F.a x < I <;>
  by_cases h6 : s.j < F.b x <;> by_cases h7 : x ∈ s.h <;>
  simp [h1, h2, h3, h4, h5, h6, h7] <;> omega
def EntOK (mem : ℕ → ℤ) (t : ℕ) (y : Fin N) : Prop :=
  mem (KKIND N + t) = kindCode (if inW F s I L y then .active
    else if inJ F s L y then .optional else .token) ∧
  mem (KMARK N + t) = (if decide (inW F s I L y ∧ F.b y = s.j) then 1 else 0) ∧
  mem (KR N + t) = F.a y + 1 ∧
  mem (KC N + t) = capCode N (if inW F s I L y then ((kcap F I L y + 1 : ℤ) : WithTop ℤ) else ⊤)
end
theorem foldl_min_bounds {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → ℤ)
    (hg : ∀ a, 0 ≤ g a) : ∀ c : ℤ, -1 ≤ c →
    -1 ≤ l.foldl (fun c a => if p a then min c (g a) else c) c ∧
    l.foldl (fun c a => if p a then min c (g a) else c) c ≤ c := by
  induction l with
  | nil => intro c hc; simp [hc]
  | cons a l ih =>
    intro c hc
    simp only [List.foldl_cons]
    split_ifs with h
    · have := ih (min c (g a)) (le_min hc (by linarith [hg a]))
      exact ⟨this.1, this.2.trans (min_le_left _ _)⟩
    · exact ih c hc
theorem kcap_bounds {N : ℕ} {D : Instance ℤ N} (hWF : DenseWF N D) (s : BatchState N) (I : ℤ)
    (hI : 0 ≤ I) (hIN : I ≤ N) (L : List (Option (ActualEdge N))) (w : Fin N) :
    -1 ≤ kcap (localInstance D s) I L w ∧ kcap (localInstance D s) I L w ≤ N := by
  have h0 : -1 ≤ min I (((localInstance D s).κ w).untopD I) ∧
      min I (((localInstance D s).κ w).untopD I) ≤ N := by
    rw [loc_κ']
    cases h : D.κ w with
    | top => simp; omega
    | coe c =>
      have := hWF.2.2.2 w c h
      simp; omega
  unfold kcap
  have := foldl_min_bounds (List.finRange N)
    (fun f => inVB L f = true ∧ (localInstance D s).r f w < QL (localInstance D s) L f)
    (fun f => (localInstance D s).a f) (fun a => (loc_wf hWF s a).1) _ h0.1
  exact ⟨this.1, this.2.trans h0.2⟩
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
def kbCapA : Stmt := .call 41 (argE 24) 26 ;; .set 42 (v 26 +' k 1)
def kbKM : Stmt := .ite (v 24 =' k 4) (.set 40 (k 0) ;; .set 41 (k 1)) (.set 40 (v 24) ;; .set 41 (k 0))
def kbCap : Stmt := .ite (v 24 =' k 4) kbCapA (.ite (v 24 =' k 0) kbCapA (.set 42 eTOP))
def kbPut : Stmt := kbKM ;; aS 25 23 ;; kbCap ;; store4
def kbX : Stmt := .call 40 (argE 24) 24 ;; .ite (v 24 =' k 3) .skip kbPut
def TokOK (mem : ℕ → ℤ) (N t : ℕ) (r : ℤ) : Prop :=
  mem (KKIND N + t) = 1 ∧ mem (KMARK N + t) = 0 ∧ mem (KR N + t) = r + 1 ∧ mem (KC N + t) = TOPV N
def Good {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ) (L : List (Option (ActualEdge N)))
    (mem : ℕ → ℤ) (t : ℕ) : Prop :=
  if h : t < (actList F s I L).length then EntOK F s I L mem t ((actList F s I L).get ⟨t, h⟩)
  else if t < (actList F s I L).length + s.q then TokOK mem N t s.i else TokOK mem N t I
def OutEq (N : ℕ) (mem mem' : ℕ → ℤ) : Prop :=
  ∀ a, (a < KB N ∨ KB N + 4 * KM N ≤ a) → mem' a = mem a
def PutE (N p : ℕ) (mem mem' : ℕ → ℤ) : Prop :=
  ∀ a, a ≠ KKIND N + p → a ≠ KMARK N + p → a ≠ KR N + p → a ≠ KC N + p → mem' a = mem a
theorem putE_out {N p : ℕ} {mem mem' : ℕ → ℤ} (hp : p < KM N) (h : PutE N p mem mem') :
    OutEq N mem mem' := by
  intro a ha
  apply h <;> ((try simp only [KK_eq, KMK_eq, KR_eq, KC_eq, KB, BASE, KM] at *); omega)
theorem putE_good {N p : ℕ} {F : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {L : List (Option (ActualEdge N))} {mem mem' : ℕ → ℤ} (hp : p < KM N) (h : PutE N p mem mem')
    (t : ℕ) (ht : t < KM N) (htp : t ≠ p) (hg : Good F s I L mem t) : Good F s I L mem' t := by
  have e1 : mem' (KKIND N + t) = mem (KKIND N + t) := by
    apply h <;> ((try simp only [KK_eq, KMK_eq, KR_eq, KC_eq, KB, BASE, KM] at *); omega)
  have e2 : mem' (KMARK N + t) = mem (KMARK N + t) := by
    apply h <;> ((try simp only [KK_eq, KMK_eq, KR_eq, KC_eq, KB, BASE, KM] at *); omega)
  have e3 : mem' (KR N + t) = mem (KR N + t) := by
    apply h <;> ((try simp only [KK_eq, KMK_eq, KR_eq, KC_eq, KB, BASE, KM] at *); omega)
  have e4 : mem' (KC N + t) = mem (KC N + t) := by
    apply h <;> ((try simp only [KK_eq, KMK_eq, KR_eq, KC_eq, KB, BASE, KM] at *); omega)
  unfold Good at hg ⊢
  split_ifs at hg ⊢ <;> simp only [EntOK, TokOK, e1, e2, e3, e4] at hg ⊢ <;> exact hg
def Aj {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ) (L : List (Option (ActualEdge N)))
    (j : ℕ) : List (Fin N) :=
  ((List.finRange N).take j).filter fun x => decide (predA F s I L x)
theorem Aj_prefix {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (L : List (Option (ActualEdge N))) (j : ℕ) : Aj F s I L j <+: actList F s I L := by
  unfold Aj actList
  exact (List.take_prefix j _).filter _
theorem Aj_succ {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (L : List (Option (ActualEdge N))) (j : ℕ) (hj : j < N) :
    Aj F s I L (j + 1) = Aj F s I L j ++ (if predA F s I L ⟨j, hj⟩ then [⟨j, hj⟩] else []) := by
  unfold Aj
  rw [finRange_take_succ j hj, List.filter_append]
  congr 1
  by_cases h : predA F s I L ⟨j, hj⟩ <;> simp [h]
theorem Aj_len {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (L : List (Option (ActualEdge N))) (j : ℕ) : (Aj F s I L j).length ≤ j := by
  unfold Aj
  exact (List.length_filter_le _ _).trans (by simp)
theorem Aj_all {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (L : List (Option (ActualEdge N))) : Aj F s I L N = actList F s I L := by
  unfold Aj actList
  rw [List.take_of_length_le (by simp)]
  rfl
def XInv {N : ℕ} (D : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ArgsAt σ N s I teb tz hl ht q2 ∧ σ.loc 23 = j ∧
  σ.loc 38 = (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length ∧ OutEq N mem σ.mem ∧
  ∀ t < (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length,
    Good (localInstance D s) s I (slots s teb tz hl ht) σ.mem t
theorem denseArr_out {N : ℕ} {D : Instance ℤ N} {mem mem' : ℕ → ℤ} (hD : DenseArr mem N D)
    (h : OutEq N mem mem') : DenseArr mem' N D := by
  intro x
  have hx := x.isLt
  have e : ∀ a, a < DK N + N → mem' a = mem a := fun a ha => h a (Or.inl (by
    unfold KB DK at *; omega))
  rw [e _ (by unfold DIS DK; omega), e _ (by unfold DA DK; omega), e _ (by unfold DB DK; omega),
    e _ (by omega)]
  exact hD x
theorem kbCapA_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hp : P[41]? = some kcapBody) (hd : d < lim.depth)
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hWF : DenseWF N D) (hA : ArgsAt σ N s I teb tz hl ht q2)
    (hI : 0 ≤ I) (hIN : I ≤ N) (w : Fin N) (h23 : σ.loc 23 = ((w : ℕ) : ℤ)) :
    Ends lim P d kbCapA σ (400 * N + 440) (fun σ' => σ'.mem = σ.mem ∧
      σ'.loc 42 = kcap (localInstance D s) I (slots s teb tz hl ht) w + 1 ∧
      ∀ t, t ≠ 26 → t ≠ 42 → σ'.loc t = σ.loc t) := by
  unfold kbCapA
  refine Ends.callB (argE_safe lim σ 24) hp hd (T₁ := 400 * N + 400) (by rw [argE_cost]; omega) ?_
  rw [argE_val, argsList hA _ h23]
  have hA' := ArgsAt.frame (N := N) (s := s) (I := I) (teb := teb) (tz := tz) (hl := hl) (ht := ht)
    (q2 := q2) [((w : ℕ) : ℤ)] σ.mem
  refine Ends.mono (kcap_ok (σ := ⟨frame (chkArgs N s I teb tz hl ht q2 ++ [((w : ℕ) : ℤ)]), σ.mem⟩) hw hsp hD hWF hA' w (by simp [frame, chkArgs])) le_rfl ?_
  rintro σ' ⟨h0, hm⟩
  have hb := kcap_bounds hWF s I hI hIN (slots s teb tz hl ht) w
  refine Ends.setL ?_ (by simp [argE_cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self, h0, abs_le, Nat.cast_one]
    constructorm* _ ∧ _, True <;> omega
  · refine ⟨by simp [hm], by simp [h0], ?_⟩
    intro t h1 h2
    simp [State.setv, Function.update_apply, h1, h2]
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
def kdOf (c : ℤ) : ℤ := if c = 4 then 0 else c
def mkOf (c : ℤ) : ℤ := if c = 4 then 1 else 0
theorem kbKM_ok (σ : State) (hw : (4 : ℤ) ≤ lim.word) :
    Ends lim P d kbKM σ 20 (· = (σ.setv 40 (kdOf (σ.loc 24))).setv 41 (mkOf (σ.loc 24))) := by
  unfold kbKM
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_ofNat] at hc
    refine Ends.seqE (Ends.setL (Q := (· = σ.setv 40 0)) (by simp; omega) (le_refl _) (by simp))
      (by simp) ?_
    refine Ends.setL (by simp; omega) (by simp) ?_
    simp [kdOf, mkOf, hc]
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_ofNat] at hc
    refine Ends.seqE (Ends.setL (Q := (· = σ.setv 40 (σ.loc 24))) (by simp) (le_refl _) (by simp))
      (by simp) ?_
    refine Ends.setL (by simp; omega) (by simp) ?_
    simp [kdOf, mkOf, hc]
theorem kbCap_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hp : P[41]? = some kcapBody) (hd : d < lim.depth)
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hWF : DenseWF N D) (hA : ArgsAt σ N s I teb tz hl ht q2)
    (hI : 0 ≤ I) (hIN : I ≤ N) (w : Fin N) (h23 : σ.loc 23 = ((w : ℕ) : ℤ)) :
    Ends lim P d kbCap σ (400 * N + 460) (fun σ' => σ'.mem = σ.mem ∧
      σ'.loc 42 = (if σ.loc 24 = 4 ∨ σ.loc 24 = 0 then
        kcap (localInstance D s) I (slots s teb tz hl ht) w + 1 else TOPV N) ∧
      ∀ t, t ≠ 26 → t ≠ 42 → σ'.loc t = σ.loc t) := by
  unfold kbCap
  refine Ends.iteL (by simp <;> omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_ofNat] at hc
    refine Ends.mono (kbCapA_ok hp hd hw hsp hD hWF hA hI hIN w h23) (by simp <;> omega) ?_
    rintro σ' ⟨h1, h2, h3⟩
    exact ⟨h1, by simp [h2, hc], h3⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_ofNat] at hc
    refine Ends.iteL (by simp <;> omega) (by simp <;> omega) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, Nat.cast_ofNat, Nat.cast_zero] at hc2
      refine Ends.mono (kbCapA_ok hp hd hw hsp hD hWF hA hI hIN w h23) (by simp <;> omega) ?_
      rintro σ' ⟨h1, h2, h3⟩
      exact ⟨h1, by simp [h2, hc2], h3⟩
    · intro hc2
      simp only [Cond.Holds, Expr.val, Nat.cast_ofNat, Nat.cast_zero] at hc2
      refine Ends.setL ?_ (by simp <;> omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, hA.l0, abs_le, Nat.cast_ofNat]
        constructorm* _ ∧ _, True <;> omega
      · refine ⟨by simp, ?_, ?_⟩
        · simp [hc, hc2, hA.l0, TOPV_eq]
        · intro t h1 h2; simp [State.setv, Function.update_apply, h2]
theorem kbPut_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {σ : State}
    (hp : P[41]? = some kcapBody) (hd : d < lim.depth)
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr σ.mem N D) (hWF : DenseWF N D) (hA : ArgsAt σ N s I teb tz hl ht q2)
    (hI : 0 ≤ I) (hIN : I ≤ N) (x : Fin N) (h23 : σ.loc 23 = ((x : ℕ) : ℤ))
    (h24 : σ.loc 24 = clsCode (localInstance D s) s I (slots s teb tz hl ht) x)
    (hc3 : clsCode (localInstance D s) s I (slots s teb tz hl ht) x ≠ 3)
    (p : ℕ) (h38 : σ.loc 38 = p) (hpK : p < KM N) :
    Ends lim P d kbPut σ (400 * N + 600) (fun σ' => σ'.loc 38 = p + 1 ∧
      ArgsAt σ' N s I teb tz hl ht q2 ∧ σ'.loc 23 = x ∧ PutE N p σ.mem σ'.mem ∧
      EntOK (localInstance D s) s I (slots s teb tz hl ht) σ'.mem p x) := by
  set F := localInstance D s with hF
  set L := slots s teb tz hl ht with hL
  set c := clsCode F s I L x with hcdef
  unfold kbPut
  refine Ends.seqE (kbKM_ok σ (by omega)) (by omega) ?_
  set σ1 := (σ.setv 40 (kdOf (σ.loc 24))).setv 41 (mkOf (σ.loc 24)) with hσ1
  have hA1 : ArgsAt σ1 N s I teb tz hl ht q2 := (hA.setv 40 (by norm_num) _).setv 41 (by norm_num) _
  have H1 : LdH lim N D s σ1 := ⟨hw, hsp, hD, hA1.l0, hA1.l1⟩
  refine Ends.seqE (aS_ok H1 25 23 x (by simp [σ1, h23])) (by omega) ?_
  set σ2 := σ1.setv 25 (F.a x) with hσ2
  have hA2 : ArgsAt σ2 N s I teb tz hl ht q2 := hA1.setv 25 (by norm_num) _
  refine Ends.seqB (T₁ := 400 * N + 460) (by omega) ?_
  refine Ends.mono (kbCap_ok (σ := σ2) hp hd hw hsp hD hWF hA2 hI hIN x (by simp [σ2, σ1, h23])) le_rfl ?_
  rintro σ3 ⟨hm3, h42, hl3⟩
  have e : ∀ t, t ≠ 26 → t ≠ 42 → σ3.loc t = σ2.loc t := hl3
  have hA3 : ArgsAt σ3 N s I teb tz hl ht q2 := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩ := hA2
    constructor <;> rw [e _ (by norm_num) (by norm_num)] <;> assumption
  have hF25 := (loc_wf hWF s x)
  have hx25 : σ3.loc 25 = F.a x := by rw [e _ (by norm_num) (by norm_num)]; simp [σ2]
  have h40 : σ3.loc 40 = kdOf c := by rw [e _ (by norm_num) (by norm_num)]; simp [σ2, σ1, h24]
  have h41 : σ3.loc 41 = mkOf c := by rw [e _ (by norm_num) (by norm_num)]; simp [σ2, σ1, h24]
  have h38' : σ3.loc 38 = p := by rw [e _ (by norm_num) (by norm_num)]; simp [σ2, σ1, h38]
  have h23' : σ3.loc 23 = x := by rw [e _ (by norm_num) (by norm_num)]; simp [σ2, σ1, h23]
  have h42' : σ3.loc 42 = if c = 4 ∨ c = 0 then kcap F I L x + 1 else TOPV N := by
    have : σ2.loc 24 = c := by simp [σ2, σ1, h24]
    rw [h42, this]
  refine Ends.mono (store4_ok hw hsp hA3.l0 p h38' hpK (by rw [hx25, hF]; omega)) (by omega) ?_
  rintro σ4 ⟨hl4, hput⟩
  have e4 : ∀ t, t ≠ 38 → σ4.loc t = σ3.loc t := by
    intro t ht; rw [hl4]; simp [Function.update_apply, ht]
  refine ⟨by rw [hl4]; simp, ?_, by rw [e4 _ (by norm_num), h23'], ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22⟩ := hA3
    constructor <;> rw [e4 _ (by norm_num)] <;> assumption
  · intro a b1 b2 b3 b4
    rw [hput.1 a b1 b2 b3 b4, hm3]; rfl
  · obtain ⟨-, k1, k2, k3, k4⟩ := hput
    rw [h40, h41, hx25, h42'] at *
    unfold EntOK
    rw [k1, k2, k3, k4]
    rcases cls_cases F s I L x with ⟨h, -⟩ | ⟨h, hW, hb⟩ | ⟨h, hW, hb⟩ | ⟨h, hJ, hW⟩ |
        ⟨h, hDd, hW, hJ⟩
    · exact absurd h hc3
    · have h' : c = 4 := h
      simp [h', hW, hb, kdOf, mkOf, kindCode, capCode]
    · have h' : c = 0 := h
      simp [h', hW, hb, kdOf, mkOf, kindCode, capCode]
    · have h' : c = 2 := h
      simp [h', hJ, hW, kdOf, mkOf, kindCode, capCode, TOPV]
    · have h' : c = 1 := h
      simp [h', hJ, hW, kdOf, mkOf, kindCode, capCode, TOPV]
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
theorem kbX_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {mem : ℕ → ℤ}
    (hp40 : P[40]? = some clsBody) (hp41 : P[41]? = some kcapBody) (hd : d < lim.depth)
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr mem N D) (hWF : DenseWF N D) (hc : s.h.card ≤ 2)
    (hI : 0 ≤ I) (hIN : I ≤ N) (j : ℕ) (hj : j < N) (σ : State)
    (hX : XInv D s I teb tz hl ht q2 mem j σ) :
    Ends lim P d kbX σ (400 * N + 1000) (fun σ' => σ'.loc 23 = j ∧
      XInv D s I teb tz hl ht q2 mem (j + 1) (σ'.setv 23 (j + 1))) := by
  obtain ⟨hA, h23, h38, hout, hgood⟩ := hX
  set x : Fin N := ⟨j, hj⟩ with hx
  have hDσ : DenseArr σ.mem N D := denseArr_out hD hout
  have hlen := Aj_len (localInstance D s) s I (slots s teb tz hl ht) j
  have hsucc := Aj_succ (localInstance D s) s I (slots s teb tz hl ht) j hj
  have hpre := Aj_prefix (localInstance D s) s I (slots s teb tz hl ht) (j + 1)
  unfold kbX
  refine Ends.callB (argE_safe lim σ 24) hp40 hd (T₁ := 300) (by rw [argE_cost]; omega) ?_
  rw [argE_val, argsList hA ((x : ℕ) : ℤ) (by simp [h23, x])]
  have hA' := ArgsAt.frame (N := N) (s := s) (I := I) (teb := teb) (tz := tz) (hl := hl) (ht := ht)
    (q2 := q2) [((x : ℕ) : ℤ)] σ.mem
  refine Ends.mono (cls_ok (σ := ⟨frame (chkArgs N s I teb tz hl ht q2 ++ [((x : ℕ) : ℤ)]), σ.mem⟩)
    hw hsp hDσ hc hA' x (by simp [frame, chkArgs])) le_rfl ?_
  rintro σ' ⟨h0, hm⟩
  set σc : State := ⟨Function.update σ.loc 24 (σ'.loc 0), σ'.mem⟩ with hσc
  have hmc : σc.mem = σ.mem := by simp [σc, hm]
  have hAc : ArgsAt σc N s I teb tz hl ht q2 := by
    have := (hA.setv 24 (by norm_num) (σ'.loc 0)).withMem σ'.mem
    exact this
  have h24c : σc.loc 24 = clsCode (localInstance D s) s I (slots s teb tz hl ht) x := by simp [σc, h0]
  have h23c : σc.loc 23 = x := by simp [σc, h23, x]
  have h38c : σc.loc 38 = (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length := by simp [σc, h38]
  refine Ends.iteL (by simp; omega) (by simp [argE_cost]) ?_ ?_
  · intro hc3
    simp only [Cond.Holds, Expr.val, h24c, Nat.cast_ofNat] at hc3
    have hnp : ¬ predA (localInstance D s) s I (slots s teb tz hl ht) x := by
      rcases cls_cases (localInstance D s) s I (slots s teb tz hl ht) x with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
        first | exact h | (exfalso; rw [h] at hc3; norm_num at hc3)
    have hAj : (Aj (localInstance D s) s I (slots s teb tz hl ht) (j + 1)) = (Aj (localInstance D s) s I (slots s teb tz hl ht) j) := by
      rw [hsucc, if_neg hnp, List.append_nil]
    refine Ends.skip' ⟨by simp [h23c, x], hAc.setv 23 (by norm_num) _, by simp, ?_, ?_, ?_⟩
    · simp [h38c, hAj]
    · intro a ha; simp [hmc, hout a ha]
    · intro t htt; rw [hAj] at htt; simp only [State.setv_mem, hmc]; exact hgood t htt
  · intro hc3
    simp only [Cond.Holds, Expr.val, h24c, Nat.cast_ofNat] at hc3
    have hpA : predA (localInstance D s) s I (slots s teb tz hl ht) x := by
      rcases cls_cases (localInstance D s) s I (slots s teb tz hl ht) x with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · exact absurd h hc3
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hpK : (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length < KM N := by unfold KM; omega
    have hDc : DenseArr σc.mem N D := by rw [hmc]; exact hDσ
    refine Ends.mono (kbPut_ok (σ := σc) hp41 hd hw hsp hDc hWF hAc hI hIN x h23c h24c hc3 _ h38c hpK)
      (by simp [argE_cost] <;> omega) ?_
    have hAj : (Aj (localInstance D s) s I (slots s teb tz hl ht) (j + 1)) = (Aj (localInstance D s) s I (slots s teb tz hl ht) j) ++ [x] := by
      rw [hsucc, if_pos hpA]
    rintro σ'' ⟨k38, kA, k23, kput, kent⟩
    refine ⟨by rw [k23], kA.setv 23 (by norm_num) _, by simp, ?_, ?_, ?_⟩
    · simp only [State.setv_loc, Function.update_of_ne (show (38 : ℕ) ≠ 23 by norm_num), k38, hAj]
      simp
    · have := putE_out hpK kput
      intro a ha; simp only [State.setv_mem]; rw [this a ha, hmc, hout a ha]
    · intro t htt
      simp only [State.setv_mem]
      rw [hAj] at htt
      simp only [List.length_append, List.length_singleton] at htt
      by_cases htp : t = (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length
      · subst htp
        have hlt : (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length < (actList (localInstance D s) s I (slots s teb tz hl ht)).length := by
          have := hpre.length_le; rw [hAj] at this; simp at this; omega
        unfold Good
        rw [dif_pos hlt]
        have hg : (actList (localInstance D s) s I (slots s teb tz hl ht)).get ⟨(Aj (localInstance D s) s I (slots s teb tz hl ht) j).length, hlt⟩ = x := by
          have e1 := hpre.getElem (i := (Aj (localInstance D s) s I (slots s teb tz hl ht) j).length) (by rw [hAj]; simp)
          simp only [List.get_eq_getElem]
          rw [← e1]
          simp only [hAj]
          simp
        rw [hg]; exact kent
      · have := hgood t (by omega)
        rw [← hmc] at this
        exact putE_good hpK kput t (by unfold KM; omega) htp this
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
def kbTok (rl : ℕ) : Stmt :=
  .set 40 (k 1) ;; .set 41 (k 0) ;; .set 25 (v rl) ;; .set 42 eTOP ;; store4
theorem kbTok_ok {N : ℕ} {σ : State} (hw : (100 * (N : ℤ) + 100) ≤ lim.word)
    (hsp : 100 * N + 100 ≤ lim.space) (h0 : σ.loc 0 = N) (rl : ℕ) (hrl : rl < 23) (hrl0 : rl ≠ 0)
    (hr : -1 ≤ σ.loc rl ∧ σ.loc rl ≤ N) (p : ℕ) (h38 : σ.loc 38 = p) (hp : p < KM N) :
    Ends lim P d (kbTok rl) σ 100 (fun σ' => σ'.loc 38 = p + 1 ∧
      (∀ t, t ≠ 25 → t ≠ 38 → t ≠ 40 → t ≠ 41 → t ≠ 42 → σ'.loc t = σ.loc t) ∧
      PutE N p σ.mem σ'.mem ∧ TokOK σ'.mem N p (σ.loc rl)) := by
  have r40 : rl ≠ 40 := by omega
  have r41 : rl ≠ 41 := by omega
  unfold kbTok
  refine Ends.setB (by simp <;> omega) (by simp) ?_
  refine Ends.setB (by simp <;> omega) (by simp) ?_
  refine Ends.setB (by simp) (by simp) ?_
  refine Ends.setB ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, State.setv_loc, Function.update_apply, abs_le,
      Nat.cast_ofNat]
    simp only [show (0 : ℕ) ≠ 25 by decide, show (0 : ℕ) ≠ 41 by decide,
      show (0 : ℕ) ≠ 40 by decide, ↓reduceIte, h0]
    constructorm* _ ∧ _, True <;> omega
  refine Ends.mono (store4_ok hw hsp ?_ p ?_ hp ?_) (by simp) ?_
  · simp [State.setv, Function.update_apply, h0]
  · simp [State.setv, Function.update_apply, h38]
  · simp [State.setv, Function.update_apply, r40, r41]; omega
  · rintro σ' ⟨hl, hput⟩
    refine ⟨by rw [hl]; simp, ?_, hput.1, ?_⟩
    · intro t a1 a2 a3 a4 a5
      rw [hl]; simp [State.setv, Function.update_apply, a1, a2, a3, a4, a5]
    · obtain ⟨-, k1, k2, k3, k4⟩ := hput
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [k1]; simp [State.setv, Function.update_apply]
      · rw [k2]; simp [State.setv, Function.update_apply]
      · rw [k3]; simp [State.setv, Function.update_apply, r40, r41]
      · rw [k4]; simp [State.setv, Function.update_apply, h0, TOPV_eq]
def TInv {N : ℕ} (D : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) (mem : ℕ → ℤ) (base j : ℕ) (σ : State) :
    Prop :=
  ArgsAt σ N s I teb tz hl ht q2 ∧ σ.loc 39 = j ∧ σ.loc 38 = ((base + j : ℕ) : ℤ) ∧
    OutEq N mem σ.mem ∧
    ∀ t < base + j, Good (localInstance D s) s I (slots s teb tz hl ht) σ.mem t
theorem ArgsAt.ofEq {N : ℕ} {s : BatchState N} {I : ℤ} {teb tz hl ht : Option (ActualEdge N)}
    {q2 : ℕ} {σ σ' : State} (h : ArgsAt σ N s I teb tz hl ht q2)
    (e : ∀ t, t < 23 → σ'.loc t = σ.loc t) : ArgsAt σ' N s I teb tz hl ht q2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  constructor <;> rw [e _ (by norm_num)] <;> assumption
theorem kbTokR_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {mem : ℕ → ℤ}
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (rl : ℕ) (hrl : rl < 23) (hrl0 : rl ≠ 0) (r : ℤ)
    (hrv : ∀ σ : State, ArgsAt σ N s I teb tz hl ht q2 → σ.loc rl = r) (hrb : -1 ≤ r ∧ r ≤ N)
    (base n : ℕ) (hbn : base + n ≤ KM N)
    (hG : ∀ t (m : ℕ → ℤ), base ≤ t → t < base + n → TokOK m N t r →
      Good (localInstance D s) s I (slots s teb tz hl ht) m t)
    (j : ℕ) (hj : j < n) (σ : State) (hT : TInv D s I teb tz hl ht q2 mem base j σ) :
    Ends lim P d (kbTok rl) σ 100 (fun σ' => σ'.loc 39 = j ∧
      TInv D s I teb tz hl ht q2 mem base (j + 1) (σ'.setv 39 (j + 1))) := by
  obtain ⟨hA, h39, h38, hout, hgood⟩ := hT
  have hrσ := hrv σ hA
  refine Ends.mono (kbTok_ok hw hsp hA.l0 rl hrl hrl0 (by rw [hrσ]; exact hrb) (base + j)
    (by rw [h38]) (by omega)) le_rfl ?_
  rintro σ' ⟨k38, kloc, kput, ktok⟩
  have hA' : ArgsAt σ' N s I teb tz hl ht q2 :=
    hA.ofEq (fun t ht => kloc t (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨by rw [kloc 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h39], hA'.setv 39 (by norm_num) _, by simp, ?_, ?_, ?_⟩
  · simp only [State.setv_loc, Function.update_of_ne (show (38 : ℕ) ≠ 39 by norm_num), k38]
    push_cast; ring
  · intro a ha
    simp only [State.setv_mem]
    rw [putE_out (by omega) kput a ha, hout a ha]
  · intro t htt
    simp only [State.setv_mem]
    by_cases htp : t = base + j
    · subst htp
      exact hG _ _ (by omega) (by omega) (by rw [hrσ] at ktok; exact ktok)
    · exact putE_good (by omega) kput t (by omega) htp (hgood t (by omega))
def kbuildBody : Stmt :=
  .set 38 (k 0) ;; forL 23 (k 0) (v 0) kbX ;; forL 39 (k 0) (v 4) (kbTok 2) ;;
    forL 39 (k 0) (v 22) (kbTok 13) ;; .set 0 (v 38)
def progKbuild : List (ℕ × Stmt) := [(30, kbuildBody), (40, clsBody), (41, kcapBody)]
theorem good_karr {N : ℕ} {F : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {L : List (Option (ActualEdge N))} {q2 : ℕ} {mem : ℕ → ℤ}
    (hg : ∀ t < bkSize F s I L q2, Good F s I L mem t) :
    KArrIs mem N (KKIND N) (bkArr F s I L q2) := by
  intro x
  have h := hg x x.isLt
  unfold Good at h
  by_cases h1 : (x : ℕ) < (actList F s I L).length
  · rw [dif_pos h1] at h
    obtain ⟨e1, e2, e3, e4⟩ := h
    simp only [bkArr, dif_pos h1]
    exact ⟨e1, by rw [e2] <;> simp, e3, e4⟩
  · rw [dif_neg h1] at h
    by_cases h2 : (x : ℕ) < (actList F s I L).length + s.q
    · rw [if_pos h2] at h
      obtain ⟨e1, e2, e3, e4⟩ := h
      simp only [bkArr, dif_neg h1, if_pos h2]
      exact ⟨by rw [e1]; rfl, by rw [e2] <;> simp, e3, by rw [e4]; rfl⟩
    · rw [if_neg h2] at h
      obtain ⟨e1, e2, e3, e4⟩ := h
      simp only [bkArr, dif_neg h1, if_neg h2]
      exact ⟨by rw [e1]; rfl, by rw [e2] <;> simp, e3, by rw [e4]; rfl⟩
theorem actList_len_le {N : ℕ} (F : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (L : List (Option (ActualEdge N))) : (actList F s I L).length ≤ N := by
  unfold actList
  exact (List.length_filter_le _ _).trans (by simp)
theorem kbuild_main {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {mem : ℕ → ℤ}
    (hp40 : P[40]? = some clsBody) (hp41 : P[41]? = some kcapBody) (hd : d < lim.depth)
    (hw : (100 * (N : ℤ) + 100) ≤ lim.word) (hsp : 100 * N + 100 ≤ lim.space)
    (hD : DenseArr mem N D) (hWF : DenseWF N D) (hV : Valid N s)
    (hI : 0 ≤ I) (hIN : I ≤ N) (hq2 : q2 ≤ N) (T : ℕ)
    (hTb : N * (1 + 7 + (400 * N + 1000)) + 300 * N + 100 ≤ T) :
    Ends lim P d kbuildBody ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ T (fun σ =>
      σ.loc 0 = (bkSize (localInstance D s) s I (slots s teb tz hl ht) q2 : ℤ) ∧
      KArrIs σ.mem N (KKIND N) (bkArr (localInstance D s) s I (slots s teb tz hl ht) q2) ∧
      Frame mem σ.mem [(KB N, 4 * KM N)]) := by
  obtain ⟨hi1, hi2, hj1, hj2, hqN, hc⟩ := hV
  have hA0 : ArgsAt ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ N s I teb tz hl ht q2 := by
    constructor <;> simp [frame, chkArgs]
  have hAL := (actList_len_le (localInstance D s) s I (slots s teb tz hl ht))
  unfold kbuildBody
  refine Ends.setB (by simp <;> omega) (by simp <;> omega) ?_
  refine Ends.forB 0 N (400 * N + 1000) (XInv D s I teb tz hl ht q2 mem) (by simp <;> omega) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨(hA0.setv 38 (by norm_num) _).setv 23 (by norm_num) _, by simp, ?_,
      fun a _ => rfl, ?_⟩
    · simp [Aj]
    · intro t ht; simp [Aj] at ht
  · rintro j σ - hj ⟨hA, h23, -⟩
    exact ⟨h23, by simp, by simp [hA.l0]⟩
  · rintro j σ - hj hX
    exact kbX_ok hp40 hp41 hd hw hsp hD hWF hc hI hIN j hj σ hX
  · simp only [forOv, Expr.cost, Nat.sub_zero]; omega
  rintro σ1 ⟨hA1, -, h381, hout1, hgood1⟩
  rw [Aj_all] at h381 hgood1
  set A := (actList (localInstance D s) s I (slots s teb tz hl ht)).length with hAdef
  refine Ends.forB 0 s.q 100 (TInv D s I teb tz hl ht q2 mem A) (by simp <;> omega) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · exact ⟨hA1.setv 39 (by norm_num) _, by simp, by simp [h381], hout1,
      fun t ht => by simpa using hgood1 t (by omega)⟩
  · rintro j σ - hj ⟨hA, h39, -⟩
    exact ⟨h39, by simp, by simp [hA.l4]⟩
  · rintro j σ - hj hX
    refine kbTokR_ok hw hsp 2 (by norm_num) (by norm_num) s.i (fun σ h => h.l2) ⟨hi1, hi2⟩ A s.q
      (by unfold KM; omega) ?_ j hj σ hX
    intro t m h1 h2 htok
    unfold Good
    rw [dif_neg (by omega), if_pos (by omega)]
    exact htok
  · simp only [forOv, Expr.cost, Nat.sub_zero]; omega
  rintro σ2 ⟨hA2, -, h382, hout2, hgood2⟩
  refine Ends.forB 0 q2 100 (TInv D s I teb tz hl ht q2 mem (A + s.q)) (by simp <;> omega) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · exact ⟨hA2.setv 39 (by norm_num) _, by simp, by simp [h382], hout2,
      fun t ht => by simpa using hgood2 t (by omega)⟩
  · rintro j σ - hj ⟨hA, h39, -⟩
    exact ⟨h39, by simp, by simp [hA.l22]⟩
  · rintro j σ - hj hX
    refine kbTokR_ok hw hsp 13 (by norm_num) (by norm_num) I (fun σ h => h.l13) ⟨by omega, hIN⟩
      (A + s.q) q2 (by unfold KM; omega) ?_ j hj σ hX
    intro t m h1 h2 htok
    unfold Good
    rw [dif_neg (by omega), if_neg (by omega)]
    exact htok
  · simp only [forOv, Expr.cost, Nat.sub_zero]; omega
  rintro σ3 ⟨hA3, -, h383, hout3, hgood3⟩
  refine Ends.setL (by simp) (by simp only [forOv, Expr.cost, Nat.sub_zero]; omega) ?_
  refine ⟨?_, ?_, ?_⟩
  · simp [h383, bkSize, hAdef]
  · simp only [State.setv_mem]
    exact good_karr (fun t ht => hgood3 t (by unfold bkSize at ht; omega))
  · intro a ha
    simp only [List.mem_singleton, forall_eq] at ha
    simp only [State.setv_mem]
    exact hout3 a ha
theorem specKbuild_ok (P : Program) (hb : ∀ p ∈ progKbuild, P[p.1]? = some p.2) :
    SpecKbuild P := by
  have h30 := hb (30, kbuildBody) (by simp [progKbuild])
  have h40 := hb (40, clsBody) (by simp [progKbuild])
  have h41 := hb (41, kcapBody) (by simp [progKbuild])
  refine ⟨kbuildBody, h30, ?_⟩
  intro lim d N D mem s I teb tz hl ht q2 hok hD hWF hpre hP
  obtain ⟨hw, hsp⟩ := kb_bounds hok
  have hd : d < lim.depth := by have := hok.depth; omega
  obtain ⟨hV, -, hIN, hq2⟩ := hpre
  have hI : 0 ≤ I := by have := hP.1.1; have := hP.2.1; omega
  refine kbuild_main h40 h41 hd hw hsp hD hWF hV hI hIN hq2 (TKB N) ?_
  unfold TKB
  have h1 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith
end KBw
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace WSR
namespace KBw
open Light TwoMasterRoommates.Capped
variable {lim : Limits} {P : Program} {d : ℕ}
def mxStep : Stmt := aS 27 26 ;; .ite (v 25 <' v 27) (.set 25 (v 27)) .skip
def chkTail : Stmt :=
  .call 30 (argE 23) 24 ;; .set 25 (k 0 -' k 1) ;; forL 26 (k 0) (v 0) mxStep ;;
    .call 5 [v 0, v 24, v 25 +' k 2] 0 ;; .skip
def chkBody : Stmt := .call 31 (argE 23) 23 ;; .ite (v 23 =' k 0) (.set 0 (k 0)) chkTail
def progChk : List (ℕ × Stmt) := [(4, chkBody)]
theorem mxStep_ok {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {σ : State}
    (H : LdH lim N D s σ) (x : Fin N) (h26 : σ.loc 26 = ((x : ℕ) : ℤ)) :
    Ends lim P d mxStep σ 40 (fun σ' => σ'.loc 25 = max (σ.loc 25) ((localInstance D s).a x) ∧
      σ'.mem = σ.mem ∧ ∀ t, t ≠ 25 → t ≠ 27 → σ'.loc t = σ.loc t) := by
  unfold mxStep
  refine Ends.seqE (aS_ok H 27 26 x h26) (by norm_num) ?_
  refine Ends.iteL (by simp) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (25 : ℕ) ≠ 27 by norm_num)] at hc
    refine Ends.setL (by simp) (by simp) ?_
    refine ⟨?_, by simp, ?_⟩
    · simp [max_eq_right hc.le]
    · intro t h1 h2; simp [State.setv, Function.update_apply, h1, h2]
  · intro hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (25 : ℕ) ≠ 27 by norm_num)] at hc
    refine Ends.skip' ⟨?_, by simp, ?_⟩
    · simp [max_eq_left (not_lt.1 hc)]
    · intro t h1 h2; simp [State.setv, Function.update_apply, h2]
def MInv {N : ℕ} (D : Instance ℤ N) (s : BatchState N) (mem : ℕ → ℤ) (bs : ℤ) (j : ℕ)
    (σ : State) : Prop :=
  σ.loc 0 = N ∧ σ.loc 1 = (if s.orientA then 1 else 0) ∧ σ.loc 24 = bs ∧ σ.loc 26 = j ∧
    σ.loc 25 = (((List.finRange N).take j).map (localInstance D s).a).foldl max (-1) ∧
    σ.mem = mem
theorem foldl_maxRank {N : ℕ} (f : Fin N → ℤ) :
    ((List.finRange N).map f).foldl max (-1) = maxRank f := by
  obtain ⟨h1, h2, h3⟩ := foldl_max_props ((List.finRange N).map f) (-1)
  symm
  apply maxRank_eq f _ h1
  · intro x; exact h2 _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
  · rcases h3 with h3 | h3
    · left; exact h3
    · right
      obtain ⟨x, -, hx⟩ := List.mem_map.1 h3
      exact ⟨x, hx⟩
theorem maxRank_le {N : ℕ} {D : Instance ℤ N} (hWF : DenseWF N D) (s : BatchState N) :
    maxRank (localInstance D s).a < N := by
  obtain ⟨-, -, h3⟩ := maxRank_props (localInstance D s).a
  rcases h3 with h3 | ⟨x, hx⟩
  · rw [h3]; omega
  · rw [← hx]; exact (loc_wf hWF s x).2.1
theorem bk_kwf {N : ℕ} {D : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} (hWF : DenseWF N D) (hq2 : q2 ≤ N)
    (hP : ABatchP (localInstance D s) s I teb tz hl ht q2) :
    KWf N (bkArr (localInstance D s) s I (slots s teb tz hl ht) q2)
      (maxRank (localInstance D s).a + 2).toNat := by
  have hSB := hP.1
  obtain ⟨hi1, hi2, -, -, hqN, -⟩ := hSB
  have hiI := hP.2.1
  have hImx := hP.2.2.1
  obtain ⟨m1, m2, -⟩ := maxRank_props (localInstance D s).a
  have mN := maxRank_le hWF s
  have hI : 0 ≤ I := by omega
  have hIN : I ≤ N := by omega
  have hAL := actList_len_le (localInstance D s) s I (slots s teb tz hl ht)
  have hR : (((maxRank (localInstance D s).a + 2).toNat : ℕ) : ℤ) =
      maxRank (localInstance D s).a + 2 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bkSize KM; omega
  · omega
  · intro x
    rw [hR]
    simp only [bkArr]
    split_ifs with h1 h2
    · have := (loc_wf hWF s ((actList (localInstance D s) s I (slots s teb tz hl ht)).get
        ⟨x, h1⟩)).1
      have := m2 ((actList (localInstance D s) s I (slots s teb tz hl ht)).get ⟨x, h1⟩)
      omega
    · omega
    · omega
  · intro x c hc
    simp only [bkArr] at hc
    split_ifs at hc with h1 h2
    · have hb := kcap_bounds hWF s I hI hIN (slots s teb tz hl ht)
        ((actList (localInstance D s) s I (slots s teb tz hl ht)).get ⟨x, h1⟩)
      have := WithTop.coe_injective hc
      omega
    · exact absurd hc WithTop.top_ne_coe
    · exact absurd hc WithTop.top_ne_coe
theorem dense_of_frameRC {N : ℕ} {D : Instance ℤ N} {mem mem' : ℕ → ℤ} (hD : DenseArr mem N D)
    (h : Frame mem mem' [RC N]) : DenseArr mem' N D := by
  intro x
  have hx := x.isLt
  have e : ∀ a, a < CSCR N → mem' a = mem a := fun a ha => h a (by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    left; exact ha)
  rw [e _ (by unfold DIS CSCR; omega), e _ (by unfold DA CSCR; omega), e _ (by unfold DB CSCR; omega),
    e _ (by unfold DK CSCR; omega)]
  exact hD x
theorem outEq_of_frame {N : ℕ} {mem mem' : ℕ → ℤ} (h : Frame mem mem' [(KB N, 4 * KM N)]) :
    OutEq N mem mem' := by
  intro a ha
  apply h a
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  exact ha
theorem tchk_bound (N : ℕ) : TPRE N + TKB N + TKO N + 100 * N + 300 ≤ TCHK N := by
  unfold TPRE TKB TKO TCHK
  have a3 : (N + 1) ^ 3 ≤ (N + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a4 : (N + 1) ^ 4 ≤ (N + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a1 : (N + 1) ^ 1 ≤ (N + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  simp only [pow_one] at a1
  nlinarith
theorem frame1 {m m' : ℕ → ℤ} {b l a : ℕ} (h : Frame m m' [(b, l)]) (ha : a < b ∨ b + l ≤ a) :
    m' a = m a :=
  h a (by intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact ha)
theorem specChk_ok (P : Program) (hb : ∀ p ∈ progChk, P[p.1]? = some p.2)
    (hPre : SpecPre P) (hKb : SpecKbuild P) (hKo : SpecKopt P) : SpecChk P := by
  have h4 := hb (4, chkBody) (by simp [progChk])
  refine ⟨chkBody, h4, ?_⟩
  intro lim d N D mem s I teb tz hl ht q2 hok hD hWF hpre
  obtain ⟨preB, hp31, hpreS⟩ := hPre
  obtain ⟨kbB, hp30, hkbS⟩ := hKb
  obtain ⟨koB, hp5, hkoS⟩ := hKo
  obtain ⟨hw, hsp⟩ := kb_bounds hok
  have hd : d < lim.depth := by have := hok.depth; omega
  have hok1 : OkL lim N (d + 1) 1 := ⟨hok.word, hok.space, by have := hok.depth; omega⟩
  have hok2 : OkL lim N (d + 1) 2 := ⟨hok.word, hok.space, by have := hok.depth; omega⟩
  have hA0 : ArgsAt ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ N s I teb tz hl ht q2 := by
    constructor <;> simp [frame, chkArgs]
  have hTb := tchk_bound N
  have mN := maxRank_le hWF s
  have m1 := (maxRank_props (localInstance D s).a).1
  unfold chkBody
  refine Ends.callB (argE_safe lim _ 23) hp31 hd (T₁ := TPRE N) (by simp [argE_cost] <;> omega) ?_
  rw [argE_val, argsList23 hA0]
  refine Ends.mono (hpreS lim (d + 1) N D mem s I teb tz hl ht q2 hok1 hD hWF hpre) le_rfl ?_
  rintro σ1 ⟨r01, riff, rout, rfr⟩
  have hA1 : ArgsAt ⟨Function.update (frame (chkArgs N s I teb tz hl ht q2)) 23 (σ1.loc 0), σ1.mem⟩
      N s I teb tz hl ht q2 := (hA0.setv 23 le_rfl (σ1.loc 0)).withMem σ1.mem
  refine Ends.iteL (by simp [argE_cost] <;> omega) (by simp [argE_cost] <;> omega) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Function.update_self] at hc
    refine Ends.setL (by simp [argE_cost] <;> omega) (by simp [argE_cost] <;> omega) ?_
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [State.setv_loc, Function.update_self, Expr.val]
      constructor
      · intro h; norm_num at h
      · intro h; have := riff.2 h.1; rw [hc] at this; norm_num at this
    · intro h; simp at h
    · intro a ha
      simp only [State.setv_mem]
      exact rfr a (fun w hw => ha w (by simp only [List.mem_singleton] at hw; subst hw; simp))
  · intro hc
    simp only [Cond.Holds, Expr.val, Function.update_self] at hc
    have h1 : σ1.loc 0 = 1 := by rcases r01 with h | h <;> simp_all
    have hP := riff.1 h1
    have hD1 := dense_of_frameRC hD rfr
    have hpre' := hpre
    obtain ⟨hV, hIm, hIN, hq2⟩ := hpre'
    unfold chkTail
    refine Ends.callB (argE_safe lim _ 23) hp30 hd (T₁ := TKB N) (by simp [argE_cost] <;> omega) ?_
    rw [argE_val, argsList23 hA1]
    refine Ends.mono (hkbS lim (d + 1) N D σ1.mem s I teb tz hl ht q2 hok1 hD1 hWF hpre hP) le_rfl ?_
    rintro σ2 ⟨k0, karr, kfr⟩
    have hD2 := denseArr_out hD1 (outEq_of_frame kfr)
    refine Ends.setB (by simp [argE_cost] <;> omega) (by simp [argE_cost] <;> omega) ?_
    refine Ends.forB 0 N 40 (MInv D s σ2.mem
      (bkSize (localInstance D s) s I (slots s teb tz hl ht) q2 : ℤ)) (by simp [argE_cost] <;> omega) (by simp)
      (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_, by simp, ?_, by simp⟩
      · simp [Function.update_apply, frame, chkArgs]
      · simp [Function.update_apply, frame, chkArgs]
      · simp [Function.update_apply, k0]
      · simp
    · rintro j σ - hj ⟨h0, -, -, h26, -⟩
      exact ⟨h26, by simp, by simp [h0]⟩
    · rintro j σ - hj ⟨h0, h1', h24, h26, h25, hm⟩
      refine Ends.mono (mxStep_ok ⟨hw, hsp, hm ▸ hD2, h0, h1'⟩ ⟨j, hj⟩ h26) le_rfl ?_
      rintro σ' ⟨m25, mm, ml⟩
      refine ⟨by rw [ml 26 (by norm_num) (by norm_num), h26], ?_, ?_, ?_, by simp, ?_, by simp [mm, hm]⟩
      · simp only [State.setv_loc, Function.update_of_ne (show (0 : ℕ) ≠ 26 by norm_num)]
        rw [ml 0 (by norm_num) (by norm_num), h0]
      · simp only [State.setv_loc, Function.update_of_ne (show (1 : ℕ) ≠ 26 by norm_num)]
        rw [ml 1 (by norm_num) (by norm_num), h1']
      · simp only [State.setv_loc, Function.update_of_ne (show (24 : ℕ) ≠ 26 by norm_num)]
        rw [ml 24 (by norm_num) (by norm_num), h24]
      · simp only [State.setv_loc, Function.update_of_ne (show (25 : ℕ) ≠ 26 by norm_num), m25, h25]
        rw [finRange_take_succ j hj, List.map_append, List.foldl_append]
        simp
    · simp [forOv, argE_cost] <;> omega
    rintro σ3 ⟨h0, -, h24, -, h25, hm⟩
    rw [List.take_of_length_le (by simp), foldl_maxRank] at h25
    have hR : (((maxRank (localInstance D s).a + 2).toNat : ℕ) : ℤ) =
        maxRank (localInstance D s).a + 2 := by omega
    have hargs : [v 0, v 24, v 25 +' k 2].map (·.val σ3) =
        [(N : ℤ), ((bkSize (localInstance D s) s I (slots s teb tz hl ht) q2 : ℕ) : ℤ),
          (((maxRank (localInstance D s).a + 2).toNat : ℕ) : ℤ)] := by
      simp [h0, h24, h25, hR]
    refine Ends.callB ?_ hp5 hd (T₁ := TKO N) (by simp [argE_cost, forOv] <;> omega) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp
      · simp
      · simp only [Expr.Safe, Expr.val, Op.eval, h25, abs_le, Nat.cast_ofNat]
        constructorm* _ ∧ _, True <;> omega
    rw [hargs]
    refine Ends.mono (hkoS lim (d + 1) N _ _ _ σ3.mem hok2 (bk_kwf hWF hq2 hP) (hm ▸ karr)) le_rfl ?_
    rintro σ4 ⟨o01, oiff, ofr⟩
    refine Ends.skip' ⟨by simpa using o01, ?_, ?_, ?_⟩
    · simp only [Function.update_self]
      rw [oiff, hR]
      exact ⟨fun h => ⟨hP, h⟩, fun h => h.2⟩
    · intro _
      have ofr' : Frame σ3.mem σ4.mem [(KKIND2 N, 4 * KM N + KMSZ N)] := ofr
      have lt1 : CHOUT N + 1 < KB N := by unfold CHOUT CSCR KB; omega
      have lt2 : KKIND2 N = KB N + 4 * KM N := rfl
      have c1 : σ4.mem (CHOUT N) = σ1.mem (CHOUT N) := by
        rw [frame1 ofr' (Or.inl (by omega)), hm, frame1 kfr (Or.inl (by omega))]
      have c2 : σ4.mem (CHOUT N + 1) = σ1.mem (CHOUT N + 1) := by
        rw [frame1 ofr' (Or.inl (by omega)), hm, frame1 kfr (Or.inl (by omega))]
      simp only
      rw [c1, c2]
      exact rout h1
    · intro a ha
      have ofr' : Frame σ3.mem σ4.mem [(KKIND2 N, 4 * KM N + KMSZ N)] := ofr
      have rfr' : Frame mem σ1.mem [(CSCR N, 8 * N + 8)] := rfr
      have lt2 : KKIND2 N = KB N + 4 * KM N := rfl
      have ha1 : a < CSCR N ∨ CSCR N + (8 * N + 8) ≤ a := ha (RC N) (by simp)
      have ha2 : a < KB N ∨ KB N + (8 * KM N + KMSZ N) ≤ a := ha (RKA N) (by simp)
      simp only
      rw [frame1 ofr' (by omega), hm, frame1 kfr (by omega), frame1 rfr' ha1]
end KBw
end WSR


