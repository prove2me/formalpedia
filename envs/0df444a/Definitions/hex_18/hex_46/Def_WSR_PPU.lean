-- Prove2me | Definitions.hex_18.hex_46.Def_WSR_PPU
-- name    : WSR_PPU
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:51.846172+00:00
-- url     : https://prove2.me/theorems/1846a2bb-39c8-5625-9e5b-16e282d18050
-- title:
--   Two-master roommates program verification unit WSR_PPU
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
namespace WSR.PU
open Light TwoMasterRoommates.Capped WSR
variable {N : ℕ}
theorem radix_inj {a b a' b' B : ℕ} (hb : b < B) (hb' : b' < B) (h : a * B + b = a' * B + b') :
    a = a' ∧ b = b' := by
  have hB : 0 < B := by omega
  have e1 : ∀ x y, y < B → (x * B + y) / B = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hy, zero_add]
  have e2 : ∀ x y, y < B → (x * B + y) % B = y := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  constructor
  · rw [← e1 a b hb, h, e1 a' b' hb']
  · rw [← e2 a b hb, h, e2 a' b' hb']
theorem radix_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at this
  omega
theorem hc1_range (h : Finset (Fin N)) : 0 ≤ hc1 N h ∧ hc1 N h ≤ N := by
  unfold hc1
  split_ifs with hh
  · exact ⟨by positivity, by exact_mod_cast (h.min' hh).isLt.le⟩
  · simp
theorem hc2_range (h : Finset (Fin N)) : 0 ≤ hc2 N h ∧ hc2 N h ≤ N := by
  unfold hc2
  split_ifs with hh
  · exact ⟨by positivity, by exact_mod_cast (h.max' hh.1).isLt.le⟩
  · simp
theorem mem_iff_hc (h : Finset (Fin N)) (hc : h.card ≤ 2) (x : Fin N) :
    x ∈ h ↔ (((x : ℕ) : ℤ) = hc1 N h ∨ ((x : ℕ) : ℤ) = hc2 N h) := by
  have hx : ((x : ℕ) : ℤ) < N := by exact_mod_cast x.isLt
  rcases Nat.lt_or_ge h.card 1 with h0 | h1
  · have : h = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    simp [hc1, hc2]
    omega
  rcases Nat.lt_or_ge h.card 2 with h1' | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show h.card = 1 by omega)
    have hne : ({a} : Finset (Fin N)).Nonempty := Finset.singleton_nonempty a
    have e1 : hc1 N {a} = ((a : ℕ) : ℤ) := by simp [hc1]
    have e2 : hc2 N {a} = N := by simp [hc2]
    rw [e1, e2]
    simp only [Finset.mem_singleton]
    constructor
    · intro h; subst h; simp
    · rintro (h | h)
      · exact Fin.ext (by exact_mod_cast h)
      · exfalso; rw [h] at hx; exact lt_irrefl _ hx
  · have hne : h.Nonempty := Finset.card_pos.mp (by omega)
    have e1 : hc1 N h = ((h.min' hne : ℕ) : ℤ) := by simp [hc1, hne]
    have e2 : hc2 N h = ((h.max' hne : ℕ) : ℤ) := by
      unfold hc2; rw [dif_pos ⟨hne, h2⟩]
    rw [e1, e2]
    have hlt : h.min' hne < h.max' hne := Finset.min'_lt_max'_of_card h (by omega)
    have hsub : ({h.min' hne, h.max' hne} : Finset (Fin N)) ⊆ h := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.min'_mem _ _
      · exact Finset.max'_mem _ _
    have hcard : ({h.min' hne, h.max' hne} : Finset (Fin N)).card = 2 :=
      Finset.card_pair (ne_of_lt hlt)
    have heq : ({h.min' hne, h.max' hne} : Finset (Fin N)) = h :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    constructor
    · intro hm
      rw [← heq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    · rintro (h' | h')
      · have : x = h.min' hne := Fin.ext (by exact_mod_cast h')
        rw [this]; exact Finset.min'_mem _ _
      · have : x = h.max' hne := Fin.ext (by exact_mod_cast h')
        rw [this]; exact Finset.max'_mem _ _
theorem hc_inj {h h' : Finset (Fin N)} (hc : h.card ≤ 2) (hc' : h'.card ≤ 2)
    (e1 : hc1 N h = hc1 N h') (e2 : hc2 N h = hc2 N h') : h = h' := by
  ext x
  rw [mem_iff_hc h hc, mem_iff_hc h' hc', e1, e2]
theorem hcode_lt (h : Finset (Fin N)) : hcode N h < HC N := by
  unfold hcode HC
  have a := hc1_range h
  have b := hc2_range h
  exact radix_lt (by omega) (by omega)
theorem hcode_inj {h h' : Finset (Fin N)} (hc : h.card ≤ 2) (hc' : h'.card ≤ 2)
    (e : hcode N h = hcode N h') : h = h' := by
  unfold hcode at e
  have a := hc1_range h
  have b := hc2_range h
  have a' := hc1_range h'
  have b' := hc2_range h'
  obtain ⟨e1, e2⟩ := radix_inj (B := N + 1) (by omega) (by omega) e
  exact hc_inj hc hc' (by omega) (by omega)
theorem ecode_lt (e : Option (ActualEdge N)) : ecode N e < EC N := by
  unfold EC
  cases e with
  | none => simp [ecode]
  | some e =>
    simp only [ecode]
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    have : (e.1 : ℕ) * N + e.2 < N * N := by
      have := radix_lt (A := N) (B := N) h1 h2
      linarith
    omega
theorem ecode_inj {e e' : Option (ActualEdge N)} (h : ecode N e = ecode N e') : e = e' := by
  cases e with
  | none =>
    cases e' with
    | none => rfl
    | some e' => simp only [ecode] at h; omega
  | some e =>
    cases e' with
    | none => simp only [ecode] at h; omega
    | some e' =>
      simp only [ecode] at h
      obtain ⟨h1, h2⟩ := radix_inj (a := (e.1 : ℕ)) (a' := (e'.1 : ℕ)) (B := N) e.2.isLt e'.2.isLt (by omega)
      have : e = e' := Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [this]
theorem gidx_lt (s : BatchState N) (hs : Valid N s) : gidx N s < GSZ N := by
  obtain ⟨hi1, hi2, hj1, hj2, hq, hh⟩ := hs
  unfold gidx GSZ
  have ho : (if s.orientA then 1 else 0) < 2 := by split_ifs <;> omega
  have h1 := radix_lt (B := N + 2) ho (show (s.i + 1).toNat < N + 2 by omega)
  have h2 := radix_lt (B := N + 2) h1 (show (s.j + 1).toNat < N + 2 by omega)
  have h3 := radix_lt (B := N + 1) h2 (show s.q < N + 1 by omega)
  have h4 := radix_lt h3 (ecode_lt s.ea)
  have h5 := radix_lt h4 (ecode_lt s.eb)
  have h6 := radix_lt h5 (ecode_lt s.z)
  have h7 := radix_lt h6 (hcode_lt s.h)
  calc _ < _ := h7
    _ = _ := by ring
theorem gidx_inj {s s' : BatchState N} (hs : Valid N s) (hs' : Valid N s')
    (e : gidx N s = gidx N s') : s = s' := by
  obtain ⟨hi1, hi2, hj1, hj2, hq, hh⟩ := hs
  obtain ⟨hi1', hi2', hj1', hj2', hq', hh'⟩ := hs'
  unfold gidx at e
  obtain ⟨e, e7⟩ := radix_inj (hcode_lt s.h) (hcode_lt s'.h) e
  obtain ⟨e, e6⟩ := radix_inj (ecode_lt s.z) (ecode_lt s'.z) e
  obtain ⟨e, e5⟩ := radix_inj (ecode_lt s.eb) (ecode_lt s'.eb) e
  obtain ⟨e, e4⟩ := radix_inj (ecode_lt s.ea) (ecode_lt s'.ea) e
  obtain ⟨e, e3⟩ := radix_inj (B := N + 1) (show s.q < N + 1 by omega) (show s'.q < N + 1 by omega) e
  obtain ⟨e, e2⟩ := radix_inj (B := N + 2) (show (s.j + 1).toNat < N + 2 by omega)
    (show (s'.j + 1).toNat < N + 2 by omega) e
  obtain ⟨e, e1⟩ := radix_inj (B := N + 2) (show (s.i + 1).toNat < N + 2 by omega)
    (show (s'.i + 1).toNat < N + 2 by omega) e
  have ho : s.orientA = s'.orientA := by
    cases h1 : s.orientA <;> cases h2 : s'.orientA <;> simp_all
  have hi : s.i = s'.i := by omega
  have hj : s.j = s'.j := by omega
  have hea := ecode_inj e4
  have heb := ecode_inj e5
  have hz := ecode_inj e6
  have hhh := hcode_inj hh hh' e7
  cases s; cases s'
  simp_all
theorem gtab_ext {mem : ℕ → ℤ} {P Q : BatchState N → Prop} (h : ∀ t, P t ↔ Q t)
    (hg : GTab mem N P) : GTab mem N Q := by
  intro s hs
  obtain ⟨a, b⟩ := hg s hs
  exact ⟨a, b.trans (h s)⟩
theorem gtab_set {mem : ℕ → ℤ} {P : BatchState N → Prop} {t : BatchState N} (ht : Valid N t)
    (hg : GTab mem N P) :
    GTab (Function.update mem (GT N + gidx N t) 1) N (fun x => P x ∨ x = t) := by
  intro s hs
  by_cases e : s = t
  · subst e; simp
  · have hne : GT N + gidx N s ≠ GT N + gidx N t := by
      intro h
      exact e (gidx_inj hs ht (by omega))
    rw [Function.update_of_ne hne]
    obtain ⟨a, b⟩ := hg s hs
    exact ⟨a, by rw [b]; simp [e]⟩
theorem gtab_frame {mem mem' : ℕ → ℤ} {P : BatchState N → Prop} (hg : GTab mem N P)
    (hf : ∀ a, GT N ≤ a → mem' a = mem a) : GTab mem' N P := by
  intro s hs
  rw [hf _ (by omega)]
  exact hg s hs
theorem frame_trans {m1 m2 m3 : ℕ → ℤ} {W : List (ℕ × ℕ)} (h1 : Frame m1 m2 W) (h2 : Frame m2 m3 W) :
    Frame m1 m3 W := fun a ha => (h2 a ha).trans (h1 a ha)
theorem frame_weaken {m1 m2 : ℕ → ℤ} {W W' : List (ℕ × ℕ)} (h : Frame m1 m2 W)
    (hW : ∀ w ∈ W, w ∈ W') : Frame m1 m2 W' := fun a ha => h a (fun w hw => ha w (hW w hw))
theorem frame_update {m : ℕ → ℤ} {W : List (ℕ × ℕ)} {a : ℕ} {v : ℤ} (w : ℕ × ℕ) (hw : w ∈ W)
    (ha : w.1 ≤ a ∧ a < w.1 + w.2) : Frame m (Function.update m a v) W := by
  intro b hb
  have := hb w hw
  rw [Function.update_of_ne (by omega)]
end WSR.PU
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PU
open Light TwoMasterRoommates.Capped WSR
variable {lim : Limits} {P : Program} {d : ℕ}
theorem pred_or_false {α : Type} (A : α → Prop) : (fun p => A p ∨ ∃ k < (0 : ℕ), (fun (_ : ℕ) (_ : α) => False) k p) = A := by
  funext p; simp
theorem rangeLoop {α : Type} {σ : State} (x : ℕ) (hi : Expr) (M Bb : ℕ) (body : Stmt)
    (J : (α → Prop) → State → Prop) (Box : ℕ → α → Prop) (A : α → Prop)
    (hJx : ∀ A σ (a : ℤ), J A σ → J A (σ.setv x a))
    (hhi : ∀ A σ, J A σ → hi.Safe lim σ ∧ hi.val σ = M)
    (hMw : (M : ℤ) + 1 ≤ lim.word)
    (hbody : ∀ (k : ℕ) (A : α → Prop) σ, k < M → J A σ → σ.loc x = k →
      Ends lim P d body σ Bb (fun σ' => σ'.loc x = k ∧ J (fun p => A p ∨ Box k p) σ'))
    (hA : J A σ) :
    Ends lim P d (forL x (.const 0) hi body) σ (1 + 1 + (M * (forOv hi + Bb) + (hi.cost + 3)))
      (fun σ' => J (fun p => A p ∨ ∃ k < M, Box k p) σ') := by
  refine Ends.forL' 0 M Bb (fun j σ => σ.loc x = j ∧ J (fun p => A p ∨ ∃ k < j, Box k p) σ)
    (by simp; omega) (by simp) (Nat.zero_le _) hMw ?_ ?_ ?_ (by simp) ?_
  · refine ⟨by simp [State.setv], ?_⟩
    have : (fun p => A p ∨ ∃ k < (0 : ℕ), Box k p) = A := by funext p; simp
    rw [this]; exact hJx _ _ _ hA
  · intro j σ _ _ hI
    obtain ⟨h1, h2⟩ := hI
    exact ⟨h1, hhi _ _ h2⟩
  · intro j σ _ hj hI
    obtain ⟨h1, h2⟩ := hI
    refine Ends.mono (hbody j _ σ hj h2 h1) le_rfl ?_
    rintro σ' ⟨h3, h4⟩
    refine ⟨h3, by simp [State.setv], ?_⟩
    have : (fun p => A p ∨ ∃ k < j + 1, Box k p) =
        (fun p => (A p ∨ ∃ k < j, Box k p) ∨ Box j p) := by
      funext p
      apply propext
      constructor
      · rintro (h | ⟨k, hk, hb⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_ge k j with h' | h'
          · exact Or.inl (Or.inr ⟨k, h', hb⟩)
          · have : k = j := by omega
            subst this; exact Or.inr hb
      · rintro ((h | ⟨k, hk, hb⟩) | hb)
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, hb⟩
        · exact Or.inr ⟨j, by omega, hb⟩
    rw [this]
    exact hJx _ _ _ h4
  · intro σ h
    exact h.2
def valid (N u v : ℕ) : Prop := (u < N ∧ v < N) ∨ (u = N ∧ v = N)
def opt (N u v : ℕ) : Option (ActualEdge N) :=
  if h : u < N ∧ v < N then some (⟨u, h.1⟩, ⟨v, h.2⟩) else none
def eUn (N : ℕ) : Option (ActualEdge N) → ℕ
  | none => N
  | some e => e.1
def eVn (N : ℕ) : Option (ActualEdge N) → ℕ
  | none => N
  | some e => e.2
theorem eU_opt {N u v : ℕ} (h : valid N u v) : eU N (opt N u v) = u ∧ eV N (opt N u v) = v := by
  unfold opt
  rcases h with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
  · rw [dif_pos ⟨h1, h2⟩]; simp [eU, eV]
  · rw [dif_neg (by omega)]; simp [eU, eV]
theorem opt_eUn {N : ℕ} (e : Option (ActualEdge N)) :
    valid N (eUn N e) (eVn N e) ∧ opt N (eUn N e) (eVn N e) = e := by
  cases e with
  | none => simp [valid, opt, eUn, eVn]
  | some e =>
    refine ⟨Or.inl ⟨e.1.isLt, e.2.isLt⟩, ?_⟩
    simp [opt, eUn, eVn, e.1.isLt, e.2.isLt]
def eN1 : Expr := .op .add (.var 0) (.const 1)
def flagBody (x y : ℕ) (inner : Stmt) : Stmt :=
  .seq (.set 23 (.const 0))
    (.seq (.ite (.lt (.var x) (.var 0))
        (.ite (.lt (.var y) (.var 0)) (.set 23 (.const 1)) .skip)
        (.ite (.lt (.var y) (.var 0)) .skip (.set 23 (.const 1))))
      (.ite (.eq (.var 23) (.const 1)) inner .skip))
def edgeLoop (x y : ℕ) (inner : Stmt) : Stmt :=
  forL x (.const 0) eN1 (forL y (.const 0) eN1 (flagBody x y inner))
theorem setv_setv (σ : State) (x : ℕ) (a b : ℤ) : (σ.setv x a).setv x b = σ.setv x b := by
  simp [State.setv, Function.update_idem]
theorem flagBody_ok {α : Type} {N : ℕ} {σ : State} (x y : ℕ) (inner : Stmt) (Bi : ℕ)
    (J : (α → Prop) → State → Prop) (Box : Option (ActualEdge N) → α → Prop) (A : α → Prop)
    (u v : ℕ) (hu : u ≤ N) (hv : v ≤ N) (hxu : σ.loc x = u) (hyv : σ.loc y = v)
    (hN : σ.loc 0 = N) (hJ : J A σ) (hx23 : x ≠ 23) (hy23 : y ≠ 23)
    (hJ23 : ∀ A σ (a : ℤ), J A σ → J A (σ.setv 23 a)) (h1w : (1 : ℤ) ≤ lim.word)
    (hinner : ∀ A σ e, J A σ → σ.loc x = eU N e → σ.loc y = eV N e →
      Ends lim P d inner σ Bi (fun σ' => σ'.loc x = σ.loc x ∧ σ'.loc y = σ.loc y ∧
        J (fun p => A p ∨ Box e p) σ')) :
    Ends lim P d (flagBody x y inner) σ (Bi + 20)
      (fun σ' => σ'.loc x = u ∧ σ'.loc y = v ∧
        J (fun p => A p ∨ (valid N u v ∧ Box (opt N u v) p)) σ') := by
  unfold flagBody
  refine Ends.setB (by simp; omega) (by simp) ?_
  have e0 : (Expr.const 0).val σ = 0 := by simp
  rw [e0]
  refine Ends.seqB (T₁ := 10) (by simp) (Q := _) ?_
  have hmid : Ends lim P d (.ite (.lt (.var x) (.var 0))
        (.ite (.lt (.var y) (.var 0)) (.set 23 (.const 1)) .skip)
        (.ite (.lt (.var y) (.var 0)) .skip (.set 23 (.const 1))))
      (σ.setv 23 0) 10
      (fun σ2 => ∃ a : ℤ, σ2 = σ.setv 23 a ∧ (a = 1 ↔ valid N u v)) := by
    have hx' : (σ.setv 23 0).loc x = u := by
      simp [State.setv, Function.update_of_ne hx23, hxu]
    have hy' : (σ.setv 23 0).loc y = v := by
      simp [State.setv, Function.update_of_ne hy23, hyv]
    have hN' : (σ.setv 23 0).loc 0 = N := by
      simp [State.setv, Function.update_of_ne (show (0:ℕ) ≠ 23 by omega), hN]
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val] at hc; rw [hx', hN'] at hc
      refine Ends.iteL (by simp) (by simp) ?_ ?_
      · intro hc2
        simp only [Cond.Holds, Expr.val] at hc2; rw [hy', hN'] at hc2
        refine Ends.setL (by simp; omega) (by simp) ?_
        refine ⟨1, by simp [setv_setv], ?_⟩
        simp [valid]; omega
      · intro hc2
        simp only [Cond.Holds, Expr.val] at hc2; rw [hy', hN'] at hc2
        refine Ends.skip' ⟨0, by simp, ?_⟩
        simp [valid]; omega
    · intro hc
      simp only [Cond.Holds, Expr.val] at hc; rw [hx', hN'] at hc
      refine Ends.iteL (by simp) (by simp) ?_ ?_
      · intro hc2
        simp only [Cond.Holds, Expr.val] at hc2; rw [hy', hN'] at hc2
        refine Ends.skip' ⟨0, by simp, ?_⟩
        simp [valid]; omega
      · intro hc2
        simp only [Cond.Holds, Expr.val] at hc2; rw [hy', hN'] at hc2
        refine Ends.setL (by simp; omega) (by simp) ?_
        refine ⟨1, by simp [setv_setv], ?_⟩
        simp [valid]; omega
  refine Ends.mono hmid le_rfl ?_
  rintro σ2 ⟨a, rfl, ha⟩
  have hx2 : (σ.setv 23 a).loc x = u := by simp [State.setv, Function.update_of_ne hx23, hxu]
  have hy2 : (σ.setv 23 a).loc y = v := by simp [State.setv, Function.update_of_ne hy23, hyv]
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    have hva : valid N u v := by
      apply ha.mp
      simpa [Cond.Holds, State.setv] using hc
    obtain ⟨e1, e2⟩ := eU_opt hva
    refine Ends.mono (hinner A _ (opt N u v) (hJ23 _ _ _ hJ) (by rw [hx2, e1])
      (by rw [hy2, e2])) (by simp) ?_
    rintro σ' ⟨h1, h2, h3⟩
    refine ⟨h1.trans hx2, h2.trans hy2, ?_⟩
    have : (fun p => A p ∨ (valid N u v ∧ Box (opt N u v) p)) = (fun p => A p ∨ Box (opt N u v) p) := by
      funext p; simp [hva]
    rw [this]; exact h3
  · intro hc
    have hva : ¬ valid N u v := by
      intro hv'
      apply hc
      simp [Cond.Holds, State.setv, ha.mpr hv']
    refine Ends.skip' ⟨hx2, hy2, ?_⟩
    have : (fun p => A p ∨ (valid N u v ∧ Box (opt N u v) p)) = A := by
      funext p; simp [hva]
    rw [this]; exact hJ23 _ _ _ hJ
def TE (N Bi : ℕ) : ℕ :=
  1 + 1 + ((N + 1) * (forOv eN1 + (1 + 1 + ((N + 1) * (forOv eN1 + (Bi + 20)) + (eN1.cost + 3)))) +
    (eN1.cost + 3))
theorem edgeLoop_ok {α : Type} {N : ℕ} {σ : State} (x y : ℕ) (inner : Stmt) (Bi : ℕ)
    (J : (α → Prop) → State → Prop) (Box : Option (ActualEdge N) → α → Prop) (A : α → Prop)
    (hxy : x ≠ y) (hx23 : x ≠ 23) (hy23 : y ≠ 23)
    (hN : ∀ A σ, J A σ → σ.loc 0 = N)
    (hJx : ∀ A σ (a : ℤ), J A σ → J A (σ.setv x a))
    (hJy : ∀ A σ (a : ℤ), J A σ → J A (σ.setv y a))
    (hJ23 : ∀ A σ (a : ℤ), J A σ → J A (σ.setv 23 a))
    (hw : (N : ℤ) + 2 ≤ lim.word)
    (hinner : ∀ A σ e, J A σ → σ.loc x = eU N e → σ.loc y = eV N e →
      Ends lim P d inner σ Bi (fun σ' => σ'.loc x = σ.loc x ∧ σ'.loc y = σ.loc y ∧
        J (fun p => A p ∨ Box e p) σ'))
    (hA : J A σ) :
    Ends lim P d (edgeLoop x y inner) σ (TE N Bi)
      (fun σ' => J (fun p => A p ∨ ∃ e, Box e p) σ') := by
  have hhi : ∀ (J' : (α → Prop) → State → Prop), (∀ A σ, J' A σ → σ.loc 0 = N) →
      ∀ A σ, J' A σ → eN1.Safe lim σ ∧ eN1.val σ = ((N + 1 : ℕ) : ℤ) := by
    intro J' hN' A σ h
    have := hN' A σ h
    simp only [eN1, Expr.Safe, Expr.val, Op.eval, this]
    refine ⟨⟨trivial, by simp; omega, ?_⟩, by push_cast; ring⟩
    rw [abs_of_nonneg (by positivity)]; omega
  have hout := rangeLoop (lim := lim) (P := P) (d := d) x eN1 (N + 1)
    (1 + 1 + ((N + 1) * (forOv eN1 + (Bi + 20)) + (eN1.cost + 3)))
    (forL y (.const 0) eN1 (flagBody x y inner)) J
    (fun u p => ∃ v < N + 1, valid N u v ∧ Box (opt N u v) p) A hJx (hhi J hN)
    (by push_cast; omega) ?_ hA
  · unfold edgeLoop TE
    refine Ends.mono hout le_rfl ?_
    intro σ' h
    have : (fun p => A p ∨ ∃ k < N + 1, ∃ v < N + 1, valid N k v ∧ Box (opt N k v) p) =
        (fun p => A p ∨ ∃ e, Box e p) := by
      funext p
      apply propext
      constructor
      · rintro (h | ⟨k, _, v, _, _, hb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, hb⟩
      · rintro (h | ⟨e, hb⟩)
        · exact Or.inl h
        · obtain ⟨hv, he⟩ := opt_eUn e
          refine Or.inr ⟨eUn N e, ?_, eVn N e, ?_, hv, by rw [he]; exact hb⟩
          · rcases hv with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
          · rcases hv with ⟨_, a⟩ | ⟨_, a⟩ <;> omega
    rw [this] at h; exact h
  · intro u A' σ hu hJ hxu
    let J' : (α → Prop) → State → Prop := fun A σ => J A σ ∧ σ.loc x = u
    have hin := rangeLoop (lim := lim) (P := P) (d := d) y eN1 (N + 1) (Bi + 20)
      (flagBody x y inner) J' (fun v p => valid N u v ∧ Box (opt N u v) p) A'
      (fun A σ a h => ⟨hJy _ _ _ h.1, by simp [State.setv, Function.update_of_ne hxy, h.2]⟩)
      (hhi J' (fun A σ h => hN A σ h.1)) (by push_cast; omega) ?_ ⟨hJ, hxu⟩
    · refine Ends.mono hin le_rfl ?_
      rintro σ' ⟨h1, h2⟩
      exact ⟨h2, h1⟩
    · intro v A'' σ hv hJ' hyv
      refine Ends.mono (flagBody_ok x y inner Bi J Box A'' u v (by omega) (by omega) hJ'.2 hyv
        (hN _ _ hJ'.1) hJ'.1 hx23 hy23 hJ23 (by omega) hinner) le_rfl ?_
      rintro σ' ⟨h1, h2, h3⟩
      exact ⟨h2, h3, h1⟩
end WSR.PU
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PU
open Light TwoMasterRoommates.Capped WSR
variable {lim : Limits} {P : Program} {d : ℕ}
def eN2 : Expr := .op .add (.var 0) (.const 2)
def eEC : Expr := .op .add (.op .mul (.var 0) (.var 0)) (.const 1)
def eHC : Expr := .op .mul eN1 eN1
def eCHOUT : Expr := .op .add (.op .mul (.const 20) (.var 0)) (.const 8)
def eDh : Expr := .op .add (.op .mul (.load eCHOUT) eN1) (.load (.op .add eCHOUT (.const 1)))
def stepS (R D : Expr) : Stmt := .set 24 (.op .add (.op .mul (.var 24) R) D)
def ecS (u v : ℕ) : Stmt :=
  .ite (.eq (.var u) (.var 0)) (.set 26 (.const 0))
    (.set 26 (.op .add (.op .add (.const 1) (.op .mul (.var u) (.var 0))) (.var v)))
def storeCode : Stmt :=
  .seq (.set 24 (.op .sub (.const 1) (.var 1)))
  (.seq (stepS eN2 (.op .add (.var 3) (.const 1)))
  (.seq (stepS eN2 (.op .add (.var 13) (.const 1)))
  (.seq (stepS eN1 (.var 22))
  (.seq (ecS 7 8)
  (.seq (stepS eEC (.var 26))
  (.seq (ecS 14 15)
  (.seq (stepS eEC (.var 26))
  (.seq (ecS 16 17)
  (.seq (stepS eEC (.var 26))
  (.seq (stepS eHC eDh)
  (.store (.op .add (.var 25) (.var 24)) (.const 1))))))))))))
theorem gsz_le_space (N : ℕ) : GSZ N ≤ SPACE N := by unfold SPACE; omega
theorem small_le_gsz (N : ℕ) : (N + 2) * (N + 2) ≤ GSZ N ∧ HC N ≤ GSZ N ∧ EC N ≤ GSZ N := by
  unfold GSZ HC EC
  have h1 : 1 ≤ N * N + 1 := by omega
  have h2 : 1 ≤ (N * N + 1) ^ 3 := Nat.one_le_pow _ _ h1
  have h3 : 1 ≤ (N + 1) * (N + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · calc (N + 2) * (N + 2) = (N + 2) * (N + 2) * 1 * 1 * 1 := by ring
      _ ≤ 2 * (N + 2) * (N + 2) * (N + 1) * (N * N + 1) ^ 3 * ((N + 1) * (N + 1)) := by
        gcongr <;> omega
  · calc (N + 1) * (N + 1) = 1 * 1 * 1 * 1 * 1 * ((N + 1) * (N + 1)) := by ring
      _ ≤ 2 * (N + 2) * (N + 2) * (N + 1) * (N * N + 1) ^ 3 * ((N + 1) * (N + 1)) := by
        gcongr <;> omega
  · calc N * N + 1 = 1 * 1 * 1 * 1 * (N * N + 1) * 1 := by ring
      _ ≤ 2 * (N + 2) * (N + 2) * (N + 1) * (N * N + 1) ^ 3 * ((N + 1) * (N + 1)) := by
        gcongr
        · omega
        · omega
        · omega
        · omega
        · exact Nat.le_self_pow (by norm_num) _
theorem le_step (g r dd : ℕ) (hr : 1 ≤ r) : g ≤ g * r + dd := by
  have := Nat.le_mul_of_pos_right g hr
  omega
theorem stepS_ok {σ : State} {T : ℕ} {Q : State → Prop} {s : Stmt} (R D : Expr) (g r dd W : ℕ)
    (h24 : σ.loc 24 = g) (hR : R.Safe lim σ ∧ R.val σ = r) (hD : D.Safe lim σ ∧ D.val σ = dd)
    (hb : g * r + dd ≤ W) (hW : (W : ℤ) ≤ lim.word)
    (h : Ends lim P d s (σ.setv 24 ((g * r + dd : ℕ) : ℤ)) T Q) :
    Ends lim P d (.seq (stepS R D) s) σ (R.cost + D.cost + 4 + T) Q := by
  have hval : (Expr.op .add (.op .mul (.var 24) R) D).val σ = ((g * r + dd : ℕ) : ℤ) := by
    simp [h24, hR.2, hD.2]
  have hgr : g * r ≤ W := le_trans (Nat.le_add_right _ _) hb
  unfold stepS
  refine Ends.mono (Ends.setK ?_ (hval ▸ h)) (by simp; omega) (fun _ h => h)
  simp only [Expr.Safe, Expr.val, Op.eval, h24, hR.2, hD.2]
  refine ⟨⟨trivial, hR.1, ?_⟩, hD.1, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hgr) hW
  · rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hb) hW
theorem ecS_ok {N : ℕ} {σ : State} (u v : ℕ) (e : Option (ActualEdge N)) (hN : σ.loc 0 = N)
    (hu : σ.loc u = eU N e) (hv : σ.loc v = eV N e) (hW : ((EC N : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (ecS u v) σ 12 (fun σ' => σ' = σ.setv 26 (ecode N e)) := by
  unfold ecS
  cases e with
  | none =>
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro _
      refine Ends.setL (by simp; unfold EC at hW; push_cast at hW; nlinarith) (by simp) ?_
      simp [ecode]
    · intro hc
      exfalso; apply hc; simp [Cond.Holds, hu, hN, eU]
  | some e =>
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    have hb : 1 + (e.1 : ℕ) * N + e.2 ≤ N * N + 1 := by
      have := radix_lt (A := N) (B := N) h1 h2
      omega
    have hb' : (e.1 : ℕ) * N ≤ N * N + 1 := by omega
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hc
      exfalso; simp [Cond.Holds, hu, hN, eU] at hc; omega
    · intro _
      unfold EC at hW
      refine Ends.setL ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, hu, hv, hN, eU, eV]
        refine ⟨⟨by simp; omega, ⟨trivial, trivial, ?_⟩, ?_⟩, trivial, ?_⟩
        · rw [abs_of_nonneg (by positivity)]
          exact le_trans (by exact_mod_cast hb') hW
        · rw [abs_of_nonneg (by positivity)]
          exact le_trans (by push_cast at hb' ⊢; linarith) hW
        · rw [abs_of_nonneg (by positivity)]
          exact le_trans (by exact_mod_cast hb) hW
      · simp [ecode, hu, hv, hN, eU, eV]
def SFr (σ τ : State) : Prop := τ.mem = σ.mem ∧ ∀ k, k ≠ 24 → k ≠ 26 → τ.loc k = σ.loc k
theorem SFr_setv {σ τ : State} (h : SFr σ τ) (k : ℕ) (hk : k = 24 ∨ k = 26) (a : ℤ) :
    SFr σ (τ.setv k a) := by
  refine ⟨h.1, fun k' h1 h2 => ?_⟩
  simp only [State.setv_loc]
  rw [Function.update_of_ne (by omega)]
  exact h.2 k' h1 h2
theorem stepSB {σ : State} {T : ℕ} {Q : State → Prop} {s : Stmt} (R D : Expr) (g r dd W : ℕ)
    (h24 : σ.loc 24 = g) (hR : R.Safe lim σ ∧ R.val σ = r) (hD : D.Safe lim σ ∧ D.val σ = dd)
    (hb : g * r + dd ≤ W) (hW : (W : ℤ) ≤ lim.word) (hT : R.cost + D.cost + 4 ≤ T)
    (h : Ends lim P d s (σ.setv 24 ((g * r + dd : ℕ) : ℤ)) (T - (R.cost + D.cost + 4)) Q) :
    Ends lim P d (.seq (stepS R D) s) σ T Q :=
  Ends.mono (stepS_ok R D g r dd W h24 hR hD hb hW h) (by omega) (fun _ h => h)
section Ex
variable {N : ℕ} {τ : State}
theorem eN1_ok (h0 : τ.loc 0 = N) (hw : (N : ℤ) + 2 ≤ lim.word) :
    eN1.Safe lim τ ∧ eN1.val τ = ((N + 1 : ℕ) : ℤ) := by
  simp only [eN1, Expr.Safe, Expr.val, Op.eval, h0]
  refine ⟨⟨trivial, by simp; omega, ?_⟩, by push_cast; ring⟩
  rw [abs_of_nonneg (by positivity)]; omega
theorem eN2_ok (h0 : τ.loc 0 = N) (hw : (N : ℤ) + 2 ≤ lim.word) :
    eN2.Safe lim τ ∧ eN2.val τ = ((N + 2 : ℕ) : ℤ) := by
  simp only [eN2, Expr.Safe, Expr.val, Op.eval, h0]
  refine ⟨⟨trivial, by simp; omega, ?_⟩, by push_cast; ring⟩
  rw [abs_of_nonneg (by positivity)]; omega
theorem eEC_ok (h0 : τ.loc 0 = N) (hw : (N : ℤ) * N + 2 ≤ lim.word) :
    eEC.Safe lim τ ∧ eEC.val τ = ((EC N : ℕ) : ℤ) := by
  have h1 : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  simp only [eEC, Expr.Safe, Expr.val, Op.eval, h0, EC]
  refine ⟨⟨⟨trivial, trivial, ?_⟩, by simp; omega, ?_⟩, by push_cast; ring⟩
  · rw [abs_of_nonneg h1]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
theorem eHC_ok (h0 : τ.loc 0 = N) (hw : ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word) :
    eHC.Safe lim τ ∧ eHC.val τ = ((HC N : ℕ) : ℤ) := by
  have hw2 : (N : ℤ) + 2 ≤ lim.word := by nlinarith
  obtain ⟨a1, a2⟩ := eN1_ok h0 hw2
  simp only [eHC, Expr.Safe, Expr.val, Op.eval, a2, HC]
  refine ⟨⟨a1, a1, ?_⟩, by push_cast; ring⟩
  rw [abs_of_nonneg (by positivity)]; push_cast; nlinarith
theorem eCH_ok (h0 : τ.loc 0 = N) (hw : 20 * (N : ℤ) + 1024 ≤ lim.word) :
    eCHOUT.Safe lim τ ∧ eCHOUT.val τ = ((CHOUT N : ℕ) : ℤ) := by
  have hN : (0 : ℤ) ≤ N := by positivity
  simp only [eCHOUT, Expr.Safe, Expr.val, Op.eval, h0]
  refine ⟨⟨⟨by simp; omega, trivial, ?_⟩, by simp; omega, ?_⟩, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
  · unfold CHOUT CSCR BASE; push_cast; ring
theorem eDh_ok (th : Finset (Fin N)) (h0 : τ.loc 0 = N)
    (hw : ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word) (hw' : 20 * (N : ℤ) + 1024 ≤ lim.word)
    (hsp : ((CHOUT N : ℕ) : ℤ) + 1 < lim.space)
    (hm1 : τ.mem (CHOUT N) = hc1 N th) (hm2 : τ.mem (CHOUT N + 1) = hc2 N th) :
    eDh.Safe lim τ ∧ eDh.val τ = ((hcode N th : ℕ) : ℤ) := by
  have hw2 : (N : ℤ) + 2 ≤ lim.word := by nlinarith
  obtain ⟨a1, a2⟩ := eCH_ok (lim := lim) h0 hw'
  obtain ⟨b1, b2⟩ := eN1_ok (lim := lim) h0 hw2
  have r1 := hc1_range th
  have r2 := hc2_range th
  have hcode_eq : ((hcode N th : ℕ) : ℤ) = hc1 N th * (N + 1) + hc2 N th := by
    unfold hcode; push_cast; rw [Int.toNat_of_nonneg r1.1, Int.toNat_of_nonneg r2.1]
  have hp1 : hc1 N th * (N + 1) ≤ (N : ℤ) * (N + 1) :=
    mul_le_mul_of_nonneg_right r1.2 (by positivity)
  have hp0 : 0 ≤ hc1 N th * (N + 1) := mul_nonneg r1.1 (by positivity)
  have ea' : τ.mem ((CHOUT N : ℕ) : ℤ).toNat = hc1 N th := by simp [hm1]
  have eb' : τ.mem (((CHOUT N : ℕ) : ℤ) + 1).toNat = hc2 N th := by
    have : (((CHOUT N : ℕ) : ℤ) + 1).toNat = CHOUT N + 1 := by omega
    rw [this, hm2]
  have hNN : (N : ℤ) * (N + 1) + N ≤ ((N : ℤ) + 2) * ((N : ℤ) + 2) := by nlinarith
  simp only [eDh, Expr.Safe, Expr.val, Op.eval, a2, b2, Nat.cast_one, ea', eb']
  refine ⟨⟨⟨⟨a1, ?A1⟩, b1, ?M⟩, ⟨⟨a1, ?C, ?D⟩, ?A2⟩, ?S⟩, ?V⟩
  case A1 => exact ⟨by positivity, by omega⟩
  case M => push_cast; rw [abs_of_nonneg hp0]; linarith
  case C => omega
  case D =>
    have hCH : ((CHOUT N : ℕ) : ℤ) = 20 * N + 8 := by unfold CHOUT CSCR BASE; push_cast; ring
    rw [hCH, abs_of_nonneg (by positivity)]; omega
  case A2 => exact ⟨by positivity, by omega⟩
  case S => push_cast; rw [abs_of_nonneg (by linarith)]; linarith
  case V => rw [hcode_eq]; push_cast; ring
end Ex
structure SF {N : ℕ} (σ : State) (s : BatchState N) (I : ℤ) (teb tz : Option (ActualEdge N))
    (q2 : ℕ) (th : Finset (Fin N)) : Prop where
  h0 : σ.loc 0 = N
  h1 : σ.loc 1 = (if s.orientA then 1 else 0)
  h3 : σ.loc 3 = s.j
  h7 : σ.loc 7 = eU N s.eb
  h8 : σ.loc 8 = eV N s.eb
  h13 : σ.loc 13 = I
  h14 : σ.loc 14 = eU N teb
  h15 : σ.loc 15 = eV N teb
  h16 : σ.loc 16 = eU N tz
  h17 : σ.loc 17 = eV N tz
  h22 : σ.loc 22 = q2
  h25 : σ.loc 25 = GT N
  hm1 : σ.mem (CHOUT N) = hc1 N th
  hm2 : σ.mem (CHOUT N + 1) = hc2 N th
def gA (N : ℕ) (o : Bool) (j I : ℤ) (q2 : ℕ) : ℕ :=
  (((if (!o) = true then 1 else 0) * (N + 2) + (j + 1).toNat) * (N + 2) + (I + 1).toNat) * (N + 1) + q2
def gB (N : ℕ) (gA : ℕ) (e1 e2 e3 : Option (ActualEdge N)) : ℕ :=
  ((gA * EC N + ecode N e1) * EC N + ecode N e2) * EC N + ecode N e3
theorem gidx_split {N : ℕ} (s : BatchState N) (I : ℤ) (teb tz : Option (ActualEdge N)) (q2 : ℕ)
    (th : Finset (Fin N)) :
    gidx N ⟨!s.orientA, s.j, I, q2, s.eb, teb, tz, th⟩ =
      gB N (gA N s.orientA s.j I q2) s.eb teb tz * HC N + hcode N th := rfl
theorem chainA {N : ℕ} {σ : State} {T T' : ℕ} {Q : State → Prop} {rest : Stmt}
    {s : BatchState N} {I : ℤ} {teb tz : Option (ActualEdge N)} {q2 : ℕ} {th : Finset (Fin N)}
    (hs : SF σ s I teb tz q2 th) (hj : -1 ≤ s.j ∧ s.j ≤ N) (hI : -1 ≤ I ∧ I ≤ N)
    (hw : ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word) (W : ℕ) (hW : (W : ℤ) ≤ lim.word)
    (hb : gA N s.orientA s.j I q2 ≤ W) (hT : 40 + T' ≤ T)
    (k : ∀ τ, SFr σ τ → τ.loc 24 = gA N s.orientA s.j I q2 → Ends lim P d rest τ T' Q) :
    Ends lim P d
      (.seq (.set 24 (.op .sub (.const 1) (.var 1)))
      (.seq (stepS eN2 (.op .add (.var 3) (.const 1)))
      (.seq (stepS eN2 (.op .add (.var 13) (.const 1)))
      (.seq (stepS eN1 (.var 22)) rest)))) σ T Q := by
  have hw2 : (N : ℤ) + 2 ≤ lim.word := by nlinarith
  have F0 : SFr σ σ := ⟨rfl, fun _ _ _ => rfl⟩
  set d1 : ℕ := if (!s.orientA) = true then 1 else 0 with hd1
  have hd1le : d1 ≤ 1 := by rw [hd1]; split_ifs <;> omega
  have hplus : ∀ τ : State, SFr σ τ → ∀ (k : ℕ) (z : ℤ), σ.loc k = z → -1 ≤ z → z ≤ N →
      k ≠ 24 → k ≠ 26 → (Expr.op .add (.var k) (.const 1)).Safe lim τ ∧
      (Expr.op .add (.var k) (.const 1)).val τ = (((z + 1).toNat : ℕ) : ℤ) := by
    intro τ hτ k z hk hz1 hz2 k1 k2
    have := hτ.2 k k1 k2
    simp only [Expr.Safe, Expr.val, Op.eval, this, hk]
    refine ⟨⟨trivial, by simp; omega, ?_⟩, by omega⟩
    rw [abs_le]; constructor <;> omega
  have hv1 : (Expr.op .sub (.const 1) (.var 1)).val σ = ((d1 : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, hs.h1, hd1]
    cases s.orientA <;> simp
  have h1w : (1 : ℤ) ≤ lim.word := by nlinarith
  have hs1 : (Expr.op .sub (.const 1) (.var 1)).Safe lim σ := by
    simp only [Expr.Safe, Expr.val, Op.eval, hs.h1]
    refine ⟨by simp; exact h1w, trivial, ?_⟩
    cases s.orientA <;> simp <;> omega
  have hbig : ((d1 * (N + 2) + (s.j + 1).toNat) * (N + 2) + (I + 1).toNat) * (N + 1) + q2 ≤ W := by
    simpa [gA, hd1] using hb
  have c3 := le_step ((d1 * (N + 2) + (s.j + 1).toNat) * (N + 2) + (I + 1).toNat) (N + 1) q2 (by omega)
  have c2 := le_step (d1 * (N + 2) + (s.j + 1).toNat) (N + 2) (I + 1).toNat (by omega)
  refine Ends.setB hs1 (by simp; omega) ?_
  rw [hv1]
  generalize hτ1 : σ.setv 24 ((d1 : ℕ) : ℤ) = τ1
  have F1 : SFr σ τ1 := hτ1 ▸ SFr_setv F0 24 (Or.inl rfl) _
  have l1 : τ1.loc 24 = ((d1 : ℕ) : ℤ) := by rw [← hτ1]; simp
  have z1 : τ1.loc 0 = N := by rw [F1.2 0 (by omega) (by omega)]; exact hs.h0
  refine stepSB eN2 _ d1 (N + 2) (s.j + 1).toNat W l1 (eN2_ok z1 hw2)
    (hplus τ1 F1 3 s.j hs.h3 hj.1 hj.2 (by omega) (by omega)) (by omega) hW
    (by simp [eN2]; omega) ?_
  generalize hτ2 : τ1.setv 24 ((d1 * (N + 2) + (s.j + 1).toNat : ℕ) : ℤ) = τ2
  have F2 : SFr σ τ2 := hτ2 ▸ SFr_setv F1 24 (Or.inl rfl) _
  have l2 : τ2.loc 24 = ((d1 * (N + 2) + (s.j + 1).toNat : ℕ) : ℤ) := by rw [← hτ2]; simp
  have z2 : τ2.loc 0 = N := by rw [F2.2 0 (by omega) (by omega)]; exact hs.h0
  refine stepSB eN2 _ _ (N + 2) (I + 1).toNat W l2 (eN2_ok z2 hw2)
    (hplus τ2 F2 13 I hs.h13 hI.1 hI.2 (by omega) (by omega)) (by omega) hW
    (by simp [eN2]; omega) ?_
  generalize hτ3 : τ2.setv 24 (((d1 * (N + 2) + (s.j + 1).toNat) * (N + 2) + (I + 1).toNat : ℕ) : ℤ) = τ3
  have F3 : SFr σ τ3 := hτ3 ▸ SFr_setv F2 24 (Or.inl rfl) _
  have l3 : τ3.loc 24 = (((d1 * (N + 2) + (s.j + 1).toNat) * (N + 2) + (I + 1).toNat : ℕ) : ℤ) := by
    rw [← hτ3]; simp
  have z3 : τ3.loc 0 = N := by rw [F3.2 0 (by omega) (by omega)]; exact hs.h0
  refine stepSB eN1 (.var 22) _ (N + 1) q2 W l3 (eN1_ok z3 hw2)
    ⟨trivial, by simp [F3.2 22 (by omega) (by omega), hs.h22]⟩ hbig hW
    (by simp [eN1, eN2]; omega) ?_
  refine Ends.mono (k _ (SFr_setv F3 24 (Or.inl rfl) _) (by simp [gA, hd1])) ?_ (fun _ h => h)
  simp [eN1, eN2]; omega
theorem chainB {N : ℕ} {σ τ0 : State} {T T' : ℕ} {Q : State → Prop} {rest : Stmt}
    {s : BatchState N} {I : ℤ} {teb tz : Option (ActualEdge N)} {q2 : ℕ} {th : Finset (Fin N)}
    (hs : SF σ s I teb tz q2 th) (F : SFr σ τ0) (g : ℕ) (hg : τ0.loc 24 = g)
    (hw : ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word) (W : ℕ) (hW : (W : ℤ) ≤ lim.word)
    (hEW : EC N ≤ W) (hb : gB N g s.eb teb tz ≤ W) (hT : 80 + T' ≤ T)
    (k : ∀ τ, SFr σ τ → τ.loc 24 = gB N g s.eb teb tz → Ends lim P d rest τ T' Q) :
    Ends lim P d
      (.seq (ecS 7 8) (.seq (stepS eEC (.var 26))
      (.seq (ecS 14 15) (.seq (stepS eEC (.var 26))
      (.seq (ecS 16 17) (.seq (stepS eEC (.var 26)) rest)))))) τ0 T Q := by
  have hEC : 1 ≤ EC N := by unfold EC; omega
  have hECw : ((EC N : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hEW) hW
  have hw3 : (N : ℤ) * N + 2 ≤ lim.word := by nlinarith
  have c6 := le_step ((g * EC N + ecode N s.eb) * EC N + ecode N teb) (EC N) (ecode N tz) hEC
  have c5 := le_step (g * EC N + ecode N s.eb) (EC N) (ecode N teb) hEC
  have hb' : ((g * EC N + ecode N s.eb) * EC N + ecode N teb) * EC N + ecode N tz ≤ W := hb
  have zz : ∀ τ : State, SFr σ τ → τ.loc 0 = N := fun τ h => by
    rw [h.2 0 (by omega) (by omega)]; exact hs.h0
  refine Ends.seqB (T₁ := 12) (by omega) ?_
  refine Ends.mono (ecS_ok 7 8 s.eb (zz _ F) (by rw [F.2 7 (by omega) (by omega)]; exact hs.h7)
    (by rw [F.2 8 (by omega) (by omega)]; exact hs.h8) hECw) le_rfl ?_
  rintro _ rfl
  generalize hτ5 : τ0.setv 26 ((ecode N s.eb : ℕ) : ℤ) = τ5
  have F5 : SFr σ τ5 := hτ5 ▸ SFr_setv F 26 (Or.inr rfl) _
  have l5 : τ5.loc 24 = (g : ℤ) := by rw [← hτ5]; simp [hg]
  have e5 : τ5.loc 26 = ((ecode N s.eb : ℕ) : ℤ) := by rw [← hτ5]; simp
  refine stepSB eEC (.var 26) g (EC N) (ecode N s.eb) W l5 (eEC_ok (zz _ F5) hw3)
    ⟨trivial, e5⟩ (by omega) hW (by simp [eEC]; omega) ?_
  generalize hτ6 : τ5.setv 24 ((g * EC N + ecode N s.eb : ℕ) : ℤ) = τ6
  have F6 : SFr σ τ6 := hτ6 ▸ SFr_setv F5 24 (Or.inl rfl) _
  have l6 : τ6.loc 24 = ((g * EC N + ecode N s.eb : ℕ) : ℤ) := by rw [← hτ6]; simp
  refine Ends.seqB (T₁ := 12) (by simp [eEC]; omega) ?_
  refine Ends.mono (ecS_ok 14 15 teb (zz _ F6) (by rw [F6.2 14 (by omega) (by omega)]; exact hs.h14)
    (by rw [F6.2 15 (by omega) (by omega)]; exact hs.h15) hECw) le_rfl ?_
  rintro _ rfl
  generalize hτ7 : τ6.setv 26 ((ecode N teb : ℕ) : ℤ) = τ7
  have F7 : SFr σ τ7 := hτ7 ▸ SFr_setv F6 26 (Or.inr rfl) _
  have l7 : τ7.loc 24 = ((g * EC N + ecode N s.eb : ℕ) : ℤ) := by rw [← hτ7]; simp [l6]
  have e7 : τ7.loc 26 = ((ecode N teb : ℕ) : ℤ) := by rw [← hτ7]; simp
  refine stepSB eEC (.var 26) _ (EC N) (ecode N teb) W l7 (eEC_ok (zz _ F7) hw3)
    ⟨trivial, e7⟩ (by omega) hW (by simp [eEC]; omega) ?_
  generalize hτ8 : τ7.setv 24 (((g * EC N + ecode N s.eb) * EC N + ecode N teb : ℕ) : ℤ) = τ8
  have F8 : SFr σ τ8 := hτ8 ▸ SFr_setv F7 24 (Or.inl rfl) _
  have l8 : τ8.loc 24 = (((g * EC N + ecode N s.eb) * EC N + ecode N teb : ℕ) : ℤ) := by
    rw [← hτ8]; simp
  refine Ends.seqB (T₁ := 12) (by simp [eEC]; omega) ?_
  refine Ends.mono (ecS_ok 16 17 tz (zz _ F8) (by rw [F8.2 16 (by omega) (by omega)]; exact hs.h16)
    (by rw [F8.2 17 (by omega) (by omega)]; exact hs.h17) hECw) le_rfl ?_
  rintro _ rfl
  generalize hτ9 : τ8.setv 26 ((ecode N tz : ℕ) : ℤ) = τ9
  have F9 : SFr σ τ9 := hτ9 ▸ SFr_setv F8 26 (Or.inr rfl) _
  have l9 : τ9.loc 24 = (((g * EC N + ecode N s.eb) * EC N + ecode N teb : ℕ) : ℤ) := by
    rw [← hτ9]; simp [l8]
  have e9 : τ9.loc 26 = ((ecode N tz : ℕ) : ℤ) := by rw [← hτ9]; simp
  refine stepSB eEC (.var 26) _ (EC N) (ecode N tz) W l9 (eEC_ok (zz _ F9) hw3)
    ⟨trivial, e9⟩ hb' hW (by simp [eEC]; omega) ?_
  refine Ends.mono (k _ (SFr_setv F9 24 (Or.inl rfl) _) (by simp [gB])) ?_ (fun _ h => h)
  simp [eEC]; omega
theorem chainC {N : ℕ} {σ τ0 : State} {T : ℕ}
    {s : BatchState N} {I : ℤ} {teb tz : Option (ActualEdge N)} {q2 : ℕ} {th : Finset (Fin N)}
    (hs : SF σ s I teb tz q2 th) (F : SFr σ τ0) (g : ℕ) (hg : τ0.loc 24 = g)
    (hw : ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word) (hw' : 20 * (N : ℤ) + 1024 ≤ lim.word)
    (hsp : ((CHOUT N : ℕ) : ℤ) + 1 < lim.space)
    (hlt : GT N + (g * HC N + hcode N th) < lim.space) (hW : ((GT N + (g * HC N + hcode N th) : ℕ) : ℤ) ≤ lim.word)
    (hT : 60 ≤ T) :
    Ends lim P d
      (.seq (stepS eHC eDh) (.store (.op .add (.var 25) (.var 24)) (.const 1))) τ0 T
      (fun σ' => σ'.mem = Function.update σ.mem (GT N + (g * HC N + hcode N th)) 1 ∧
        ∀ k, k ≠ 24 → k ≠ 26 → σ'.loc k = σ.loc k) := by
  have zz : τ0.loc 0 = N := by rw [F.2 0 (by omega) (by omega)]; exact hs.h0
  have hm1 : τ0.mem (CHOUT N) = hc1 N th := by rw [F.1]; exact hs.hm1
  have hm2 : τ0.mem (CHOUT N + 1) = hc2 N th := by rw [F.1]; exact hs.hm2
  have hb0 : g * HC N + hcode N th ≤ GT N + (g * HC N + hcode N th) := by omega
  refine stepSB eHC eDh g (HC N) (hcode N th) _ hg (eHC_ok zz hw)
    (eDh_ok th zz hw hw' hsp hm1 hm2) hb0 hW (by simp [eHC, eDh, eCHOUT, eN1]; omega) ?_
  generalize hτ : τ0.setv 24 ((g * HC N + hcode N th : ℕ) : ℤ) = τ
  have F1 : SFr σ τ := hτ ▸ SFr_setv F 24 (Or.inl rfl) _
  have l24 : τ.loc 24 = ((g * HC N + hcode N th : ℕ) : ℤ) := by rw [← hτ]; simp
  have l25 : τ.loc 25 = GT N := by rw [F1.2 25 (by omega) (by omega)]; exact hs.h25
  have haddr : (Expr.op .add (.var 25) (.var 24)).val τ = ((GT N + (g * HC N + hcode N th) : ℕ) : ℤ) := by
    simp [l25, l24]
  have h1w : (1 : ℤ) ≤ lim.word := by nlinarith
  refine Ends.storeL ?_ (by simp; exact h1w) ?_ (by simp [eHC, eDh, eCHOUT, eN1]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l25, l24]
    refine ⟨trivial, trivial, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    push_cast at hW ⊢; linarith
  · rw [haddr]
    exact ⟨by positivity, by exact_mod_cast hlt⟩
  · rw [haddr]
    simp only [State.setm_mem, State.setm_loc, Int.toNat_natCast]
    exact ⟨by rw [F1.1]; simp, fun k k1 k2 => F1.2 k k1 k2⟩
theorem storeCode_ok {N : ℕ} {σ : State} (s : BatchState N) (I : ℤ)
    (teb tz : Option (ActualEdge N)) (q2 : ℕ) (th : Finset (Fin N))
    (hok : OkL lim N d 4) (hs : SF σ s I teb tz q2 th)
    (hval : Valid N ⟨!s.orientA, s.j, I, q2, s.eb, teb, tz, th⟩) :
    Ends lim P d storeCode σ 400 (fun σ' =>
      σ'.mem = Function.update σ.mem (GT N + gidx N ⟨!s.orientA, s.j, I, q2, s.eb, teb, tz, th⟩) 1 ∧
      ∀ k, k ≠ 24 → k ≠ 26 → σ'.loc k = σ.loc k) := by
  obtain ⟨hw0, hsp0, _⟩ := hok
  have hgsz := gsz_le_space N
  have hsm := small_le_gsz N
  have hlt := gidx_lt _ hval
  obtain ⟨hi1, hi2, hj1, hj2, hq, hh⟩ := hval
  have hSw : ((SPACE N : ℕ) : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ SPACE N := by positivity
    nlinarith
  have hW : ((GSZ N : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hgsz) hSw
  have hw : ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word := by
    have : (((N + 2) * (N + 2) : ℕ) : ℤ) ≤ GSZ N := by exact_mod_cast hsm.1
    push_cast at this; linarith
  have hspace : SPACE N ≤ lim.space := hsp0
  have hCH : CHOUT N + 1 < SPACE N := by unfold CHOUT CSCR SPACE GT KMS KB BASE; omega
  have hw' : 20 * (N : ℤ) + 1024 ≤ lim.word := by
    have : ((CHOUT N + 1 : ℕ) : ℤ) ≤ SPACE N := by exact_mod_cast hCH.le
    unfold CHOUT CSCR BASE at this; push_cast at this; nlinarith
  rw [gidx_split] at hlt ⊢
  have hHC : 1 ≤ HC N := by unfold HC; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have cB := le_step (gB N (gA N s.orientA s.j I q2) s.eb teb tz) (HC N) (hcode N th) hHC
  have cA : gA N s.orientA s.j I q2 ≤ gB N (gA N s.orientA s.j I q2) s.eb teb tz := by
    have hEC : 1 ≤ EC N := by unfold EC; omega
    unfold gB
    have := le_step (gA N s.orientA s.j I q2) (EC N) (ecode N s.eb) hEC
    have := le_step (gA N s.orientA s.j I q2 * EC N + ecode N s.eb) (EC N) (ecode N teb) hEC
    have := le_step ((gA N s.orientA s.j I q2 * EC N + ecode N s.eb) * EC N + ecode N teb) (EC N)
      (ecode N tz) hEC
    omega
  unfold storeCode
  refine chainA hs ⟨by simpa using hi1, by simpa using hi2⟩ ⟨by simpa using hj1, by simpa using hj2⟩ hw (GSZ N) hW (by omega)
    (T' := 360) (by omega) ?_
  intro τ F hg
  refine chainB hs F _ hg hw (GSZ N) hW hsm.2.2 (by omega) (T' := 280) (by omega) ?_
  intro τ' F' hg'
  have hsp' : GT N + (gB N (gA N s.orientA s.j I q2) s.eb teb tz * HC N + hcode N th) < lim.space := by
    unfold SPACE at hspace; omega
  refine chainC hs F' _ hg' hw hw' (by have := hCH; push_cast; omega) hsp' ?_ (by omega)
  have : ((GT N + (gB N (gA N s.orientA s.j I q2) s.eb teb tz * HC N + hcode N th) : ℕ) : ℤ) ≤ SPACE N := by
    unfold SPACE; push_cast; omega
  linarith
end WSR.PU
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PU
open Light TwoMasterRoommates.Capped WSR
structure Prm (N : ℕ) where
  I : ℤ
  teb : Option (ActualEdge N)
  tz : Option (ActualEdge N)
  hl : Option (ActualEdge N)
  ht : Option (ActualEdge N)
  q2 : ℕ
section Defs
variable {N : ℕ}
def Hit (D : Instance ℤ N) (s : BatchState N) (A : Prm N → Prop) (t : BatchState N) : Prop :=
  ∃ p : Prm N, A p ∧ t = succE s (localInstance D s) p.I p.teb p.tz p.hl p.ht p.q2 ∧
    ABatchE (localInstance D s) s p.I p.teb p.tz p.hl p.ht p.q2
def Lset (L : List (ℕ × ℤ)) (σ : State) : Prop := ∀ p ∈ L, σ.loc p.1 = p.2
theorem Lset_get {L : List (ℕ × ℤ)} {σ : State} (h : Lset L σ) {k : ℕ} {v : ℤ} (hk : (k, v) ∈ L) :
    σ.loc k = v := h _ hk
theorem Lset_setv {L : List (ℕ × ℤ)} {σ : State} (h : Lset L σ) (z : ℕ) (hz : ∀ p ∈ L, p.1 ≠ z)
    (a : ℤ) : Lset L (σ.setv z a) := by
  intro p hp
  simp only [State.setv_loc]
  rw [Function.update_of_ne (hz p hp)]
  exact h p hp
theorem Lset_append {L L' : List (ℕ × ℤ)} {σ : State} : Lset (L ++ L') σ ↔ Lset L σ ∧ Lset L' σ := by
  unfold Lset
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp
theorem Lset_of_eq {L : List (ℕ × ℤ)} {σ σ' : State} (h : Lset L σ) (hl : ∀ p ∈ L, σ'.loc p.1 = σ.loc p.1) :
    Lset L σ' := fun p hp => (hl p hp).trans (h p hp)
noncomputable def baseL (N : ℕ) (s : BatchState N) : List (ℕ × ℤ) :=
  [(0, N), (1, if s.orientA then 1 else 0), (2, s.i), (3, s.j), (4, s.q), (5, eU N s.ea),
    (6, eV N s.ea), (7, eU N s.eb), (8, eV N s.eb), (9, eU N s.z), (10, eV N s.z),
    (11, hc1 N s.h), (12, hc2 N s.h), (25, GT N)]
theorem baseL_idx (N : ℕ) (s : BatchState N) : ∀ p ∈ baseL N s, p.1 < 13 ∨ p.1 = 25 := by
  intro p hp
  simp only [baseL, List.mem_cons, List.not_mem_nil] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first | (subst h; simp) | exact absurd h id
def InvT (D : Instance ℤ N) (mem0 : ℕ → ℤ) (s : BatchState N) (S : BatchState N → Prop)
    (A : Prm N → Prop) (σ : State) : Prop :=
  Lset (baseL N s) σ ∧ DenseArr σ.mem N D ∧ GTab σ.mem N (fun t => S t ∨ Hit D s A t) ∧
    Frame mem0 σ.mem [RG N, RC N, RKA N]
theorem InvT_setv {D : Instance ℤ N} {mem0 : ℕ → ℤ} {s : BatchState N} {S : BatchState N → Prop}
    {A : Prm N → Prop} {σ : State} (h : InvT D mem0 s S A σ) (z : ℕ) (hz : 13 ≤ z) (hz' : z ≠ 25)
    (a : ℤ) : InvT D mem0 s S A (σ.setv z a) := by
  refine ⟨Lset_setv h.1 z (fun p hp => ?_) a, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases baseL_idx N s p hp with h1 | h1 <;> omega
theorem InvT_ext {D : Instance ℤ N} {mem0 : ℕ → ℤ} {s : BatchState N} {S : BatchState N → Prop}
    {A B : Prm N → Prop} {σ : State} (h : InvT D mem0 s S A σ) (e : A = B) : InvT D mem0 s S B σ :=
  e ▸ h
def l1 (I : ℤ) : List (ℕ × ℤ) := [(13, I)]
def l2 (I : ℤ) (teb : Option (ActualEdge N)) : List (ℕ × ℤ) :=
  l1 I ++ [(14, eU N teb), (15, eV N teb)]
def l3 (I : ℤ) (teb tz : Option (ActualEdge N)) : List (ℕ × ℤ) :=
  l2 I teb ++ [(16, eU N tz), (17, eV N tz)]
def l4 (I : ℤ) (teb tz hl : Option (ActualEdge N)) : List (ℕ × ℤ) :=
  l3 I teb tz ++ [(18, eU N hl), (19, eV N hl)]
def l5 (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) : List (ℕ × ℤ) :=
  l4 I teb tz hl ++ [(20, eU N ht), (21, eV N ht)]
theorem l5_idx (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) :
    ∀ p ∈ l5 I teb tz hl ht, 13 ≤ p.1 ∧ p.1 ≤ 21 := by
  intro p hp
  simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h <;>
    first | (subst h; simp) | exact absurd h id
theorem base_vals {s : BatchState N} {σ : State} (hb : Lset (baseL N s) σ) :
    σ.loc 0 = N ∧ σ.loc 1 = (if s.orientA then 1 else 0) ∧ σ.loc 2 = s.i ∧ σ.loc 3 = s.j ∧
    σ.loc 4 = s.q ∧ σ.loc 5 = eU N s.ea ∧ σ.loc 6 = eV N s.ea ∧ σ.loc 7 = eU N s.eb ∧
    σ.loc 8 = eV N s.eb ∧ σ.loc 9 = eU N s.z ∧ σ.loc 10 = eV N s.z ∧ σ.loc 11 = hc1 N s.h ∧
    σ.loc 12 = hc2 N s.h ∧ σ.loc 25 = GT N :=
  ⟨hb (0, (N : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (1, (if s.orientA then 1 else 0 : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (2, (s.i : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (3, (s.j : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (4, (s.q : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (5, (eU N s.ea : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (6, (eV N s.ea : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (7, (eU N s.eb : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (8, (eV N s.eb : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (9, (eU N s.z : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (10, (eV N s.z : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (11, (hc1 N s.h : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (12, (hc2 N s.h : ℤ)) (by simp only [baseL, List.mem_cons]; simp),
    hb (25, (GT N : ℤ)) (by simp only [baseL, List.mem_cons]; simp)⟩
theorem l5_vals {I : ℤ} {teb tz hl ht : Option (ActualEdge N)} {σ : State}
    (h : Lset (l5 I teb tz hl ht) σ) :
    σ.loc 13 = I ∧ σ.loc 14 = eU N teb ∧ σ.loc 15 = eV N teb ∧ σ.loc 16 = eU N tz ∧
    σ.loc 17 = eV N tz ∧ σ.loc 18 = eU N hl ∧ σ.loc 19 = eV N hl ∧ σ.loc 20 = eU N ht ∧
    σ.loc 21 = eV N ht :=
  ⟨h (13, I) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (14, eU N teb) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (15, eV N teb) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (16, eU N tz) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (17, eV N tz) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (18, eU N hl) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (19, eV N hl) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (20, eU N ht) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp),
    h (21, eV N ht) (by simp only [l5, l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons]; simp)⟩
def C5 (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) : Prm N → Prop :=
  fun p => p.I = I ∧ p.teb = teb ∧ p.tz = tz ∧ p.hl = hl ∧ p.ht = ht ∧ p.q2 ≤ N
def C4 (I : ℤ) (teb tz hl : Option (ActualEdge N)) : Prm N → Prop :=
  fun p => p.I = I ∧ p.teb = teb ∧ p.tz = tz ∧ p.hl = hl ∧ p.q2 ≤ N
def C3 (I : ℤ) (teb tz : Option (ActualEdge N)) : Prm N → Prop :=
  fun p => p.I = I ∧ p.teb = teb ∧ p.tz = tz ∧ p.q2 ≤ N
def C2 (I : ℤ) (teb : Option (ActualEdge N)) : Prm N → Prop :=
  fun p => p.I = I ∧ p.teb = teb ∧ p.q2 ≤ N
def C1 (I : ℤ) : Prm N → Prop := fun p => p.I = I ∧ p.q2 ≤ N
def C0 : Prm N → Prop := fun p => 0 ≤ p.I ∧ p.I < N ∧ p.q2 ≤ N
end Defs
def chkArgsE : List Expr :=
  [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10,
    .var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17, .var 18, .var 19, .var 20,
    .var 21, .var 22]
def body6 : Stmt := .seq (.call iChk chkArgsE 23) (.ite (.eq (.var 23) (.const 1)) storeCode .skip)
def loopQ : Stmt := forL 22 (.const 0) eN1 body6
def loopHT : Stmt := edgeLoop 20 21 loopQ
def loopHL : Stmt := edgeLoop 18 19 loopHT
def loopTZ : Stmt := edgeLoop 16 17 loopHL
def loopTEB : Stmt := edgeLoop 14 15 loopTZ
def loopI : Stmt := forL 13 (.const 0) (.var 0) loopTEB
def eGT : Expr :=
  .op .add (.op .add (.op .mul (.const 52) (.var 0)) (.const 40))
    (.op .mul (.const 8) (.op .mul (.op .add (.var 0) (.const 4))
      (.op .mul (.op .add (.op .mul (.const 3) (.var 0)) (.const 5))
        (.op .add (.op .mul (.const 3) (.var 0)) (.const 5)))))
def pushBody : Stmt := .seq (.set 25 eGT) loopI
end WSR.PU
namespace WSR
def progPush : List (ℕ × Light.Stmt) := [(iPush, WSR.PU.pushBody)]
end WSR
namespace WSR.PU
open Light TwoMasterRoommates.Capped WSR
def B6 (N : ℕ) : ℕ := TCHK N + 1000
def BQ (N : ℕ) : ℕ := 1 + 1 + ((N + 1) * (forOv eN1 + B6 N) + (eN1.cost + 3))
def B4 (N : ℕ) : ℕ := TE N (BQ N)
def B3 (N : ℕ) : ℕ := TE N (B4 N)
def B2 (N : ℕ) : ℕ := TE N (B3 N)
def B1 (N : ℕ) : ℕ := TE N (B2 N)
def BI (N : ℕ) : ℕ := 1 + 1 + (N * (forOv (.var 0) + B1 N) + ((Expr.var 0).cost + 3))
section Facts
variable {lim : Limits} {N d : ℕ}
theorem okl_word (h : OkL lim N d 4) : (N : ℤ) * N + 1024 ≤ lim.word ∧
    ((N : ℤ) + 2) * ((N : ℤ) + 2) ≤ lim.word ∧ (GT N : ℤ) * 2 + 1024 ≤ lim.word := by
  have h1 := h.word
  have hs : (GT N : ℤ) + 8 ≤ SPACE N := by unfold SPACE; push_cast; omega
  have hg : (52 * (N : ℤ) + 40) ≤ GT N := by unfold GT KMS KB KM BASE; push_cast; omega
  have hk : (8 * ((N : ℤ) + 4) * (3 * N + 5) ^ 2) ≤ GT N := by
    unfold GT KMS KMSZ KB KM BASE; push_cast; nlinarith
  have hNN : (N : ℤ) * N ≤ 8 * ((N : ℤ) + 4) * (3 * N + 5) ^ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem okl_down (h : OkL lim N d 4) : OkL lim N (d + 1) 3 :=
  ⟨h.word, h.space, by have := h.depth; omega⟩
end Facts
theorem foldl_max_lt (c : ℤ) : ∀ (l : List ℤ) (init : ℤ), init < c → (∀ x ∈ l, x < c) →
    l.foldl max init < c := by
  intro l
  induction l with
  | nil => intro init h _; simpa using h
  | cons a l ih =>
    intro init h hl
    simp only [List.foldl_cons]
    exact ih _ (max_lt h (hl a (by simp))) (fun x hx => hl x (by simp [hx]))
theorem maxRank_lt {N : ℕ} (f : Fin N → ℤ) (hf : ∀ v, f v < N) : maxRank f < N := by
  unfold maxRank
  apply foldl_max_lt _ _ _ (by omega)
  intro x hx
  rw [Finset.mem_toList] at hx
  unfold attained at hx
  simp only [Finset.mem_image] at hx
  obtain ⟨v, _, rfl⟩ := hx
  exact hf v
theorem abatchP_card {N : ℕ} {F : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} (h : ABatchP F s I teb tz hl ht q2) :
    (thE F s I teb tz hl ht).card ≤ 2 := by
  dsimp only [ABatchP] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem abatch_range {N : ℕ} {D : Instance ℤ N} (hWF : DenseWF N D) {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ}
    (h : ABatchE (localInstance D s) s I teb tz hl ht q2) : 0 ≤ I ∧ I < N ∧ q2 ≤ N := by
  have hP := h.1
  dsimp only [ABatchP] at hP
  obtain ⟨hSB, hsi, hIm, hq, _⟩ := hP
  have hsb := hSB.1
  have hmr : maxRank (localInstance D s).a < N := by
    apply maxRank_lt
    intro v
    unfold localInstance
    split_ifs
    · exact (hWF.2.1 v).2
    · exact (hWF.2.2.1 v).2
  exact ⟨by omega, by omega, hq⟩
theorem densearr_frame {N : ℕ} {D : Instance ℤ N} {m m' : ℕ → ℤ} (h : DenseArr m N D)
    (hf : ∀ a, a < CSCR N → m' a = m a) : DenseArr m' N D := by
  intro v
  have hv := v.isLt
  have e1 : m' (DIS N + v) = m (DIS N + v) := hf _ (by unfold DIS CSCR; omega)
  have e2 : m' (DA N + v) = m (DA N + v) := hf _ (by unfold DA CSCR; omega)
  have e3 : m' (DB N + v) = m (DB N + v) := hf _ (by unfold DB CSCR; omega)
  have e4 : m' (DK N + v) = m (DK N + v) := hf _ (by unfold DK CSCR; omega)
  rw [e1, e2, e3, e4]
  exact h v
theorem chkframe_low {N : ℕ} {m m' : ℕ → ℤ} (hf : Frame m m' [RC N, RKA N]) :
    ∀ a, a < CSCR N → m' a = m a := by
  intro a ha
  apply hf
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · left; exact ha
  · left; unfold RKA KB CSCR at *; simp only; omega
theorem chkframe_high {N : ℕ} {m m' : ℕ → ℤ} (hf : Frame m m' [RC N, RKA N]) :
    ∀ a, GT N ≤ a → m' a = m a := by
  intro a ha
  apply hf
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · right; unfold RC GT KMS KB CSCR BASE at *; simp only; omega
  · right; unfold RKA GT KMS at *; simp only; omega
section Body
variable {lim : Limits} {P : Program} {d N : ℕ} {D : Instance ℤ N} {mem0 : ℕ → ℤ}
  {s : BatchState N} {S : BatchState N → Prop}
theorem args_eq {σ : State} (hb : Lset (baseL N s) σ) {I : ℤ} {teb tz hl ht : Option (ActualEdge N)}
    (h5 : Lset (l5 I teb tz hl ht) σ) {q2 : ℕ} (hq : σ.loc 22 = q2) :
    chkArgsE.map (·.val σ) = chkArgs N s I teb tz hl ht q2 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -⟩ := base_vals hb
  obtain ⟨f13, f14, f15, f16, f17, f18, f19, f20, f21⟩ := l5_vals h5
  simp only [chkArgsE, List.map_cons, List.map_nil, Expr.val, chkArgs, e0, e1, e2, e3, e4, e5, e6,
    e7, e8, e9, e10, e11, e12, f13, f14, f15, f16, f17, f18, f19, f20, f21, hq]
theorem body6_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (A : Prm N → Prop) (σ : State) (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ)
    (hJ : InvT D mem0 s S A σ ∧ Lset (l5 I teb tz hl ht) σ) (hq : σ.loc 22 = q2)
    (hq2 : q2 < N + 1) (hI : -1 ≤ I ∧ I ≤ N) :
    Ends lim P d body6 σ (B6 N) (fun σ' => σ'.loc 22 = q2 ∧
      InvT D mem0 s S (fun p => A p ∨ p = ⟨I, teb, tz, hl, ht, q2⟩) σ' ∧
      Lset (l5 I teb tz hl ht) σ') := by
  obtain ⟨⟨hb, hda, hgt, hfr⟩, h5⟩ := hJ
  obtain ⟨bchk, hp, hspec⟩ := hC
  have hargs := args_eq hb h5 hq
  unfold body6
  refine Ends.callB (T₁ := TCHK N) (by simp [chkArgsE]) hp (by have := hok.depth; omega)
    (by simp [chkArgsE, B6] <;> omega) ?_
  rw [hargs]
  refine Ends.mono (hspec lim (d + 1) N D σ.mem s I teb tz hl ht q2 (okl_down hok) hda hWF
    ⟨hvs, hI.1, hI.2, by omega⟩) le_rfl ?_
  rintro σ' ⟨hr01, hrE, hrCH, hcf⟩
  set σ1 : State := ⟨Function.update σ.loc 23 (σ'.loc 0), σ'.mem⟩ with hσ1
  have hloc : ∀ k, k ≠ 23 → σ1.loc k = σ.loc k := fun k hk => by
    simp [hσ1, Function.update_of_ne hk]
  have hb1 : Lset (baseL N s) σ1 := Lset_of_eq hb (fun p hp => hloc _ (by
    rcases baseL_idx N s p hp with h1 | h1 <;> omega))
  have h51 : Lset (l5 I teb tz hl ht) σ1 := Lset_of_eq h5 (fun p hp => hloc _ (by
    have := l5_idx I teb tz hl ht p hp; omega))
  have hq1 : σ1.loc 22 = q2 := by rw [hloc 22 (by omega)]; exact hq
  have hda1 : DenseArr σ1.mem N D := densearr_frame hda (chkframe_low hcf)
  have hgt1 : GTab σ1.mem N (fun t => S t ∨ Hit D s A t) := gtab_frame hgt (chkframe_high hcf)
  have hfr1 : Frame mem0 σ1.mem [RG N, RC N, RKA N] :=
    frame_trans hfr (frame_weaken hcf (by simp))
  have h23 : σ1.loc 23 = σ'.loc 0 := by simp [hσ1]
  have hcost : (List.map Expr.cost chkArgsE).sum = 23 := by simp [chkArgsE]
  rw [hcost]
  refine Ends.iteL (by simp; nlinarith [(okl_word hok).1]) (by simp [B6] <;> omega) ?_ ?_
  · intro hc
    have hr1 : σ'.loc 0 = 1 := by simpa [Cond.Holds, h23] using hc
    have hE := hrE.mp hr1
    obtain ⟨hm1, hm2⟩ := hrCH hr1
    set th := thE (localInstance D s) s I teb tz hl ht with hth
    have hcard : th.card ≤ 2 := abatchP_card hE.1
    have hval : Valid N ⟨!s.orientA, s.j, I, q2, s.eb, teb, tz, th⟩ :=
      ⟨by simpa using hvs.2.2.1, by simpa using hvs.2.2.2.1, hI.1, hI.2, show q2 ≤ N by omega, hcard⟩
    have hSF : SF σ1 s I teb tz q2 th := by
      obtain ⟨e0, e1, -, e3, -, -, -, e7, e8, -, -, -, -, e25⟩ := base_vals hb1
      obtain ⟨f13, f14, f15, f16, f17, -⟩ := l5_vals h51
      exact ⟨e0, e1, e3, e7, e8, f13, f14, f15, f16, f17, hq1, e25, hm1, hm2⟩
    refine Ends.mono (storeCode_ok s I teb tz q2 th hok hSF hval) (by simp [B6] <;> omega) ?_
    rintro σ'' ⟨hmem, hlc⟩
    have hsuc : (⟨!s.orientA, s.j, I, q2, s.eb, teb, tz, th⟩ : BatchState N) =
        succE s (localInstance D s) I teb tz hl ht q2 := rfl
    have hlt := gidx_lt _ hval
    refine ⟨by rw [hlc 22 (by omega) (by omega)]; exact hq1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Lset_of_eq hb1 (fun p hp => hlc _ (by rcases baseL_idx N s p hp with h1 | h1 <;> omega)
        (by rcases baseL_idx N s p hp with h1 | h1 <;> omega))
    · rw [hmem]
      exact densearr_frame hda1 (fun a ha => by
        rw [Function.update_of_ne]
        unfold GT KMS KB CSCR BASE at *; omega)
    · rw [hmem]
      have := gtab_set hval hgt1
      refine gtab_ext (fun t => ?_) this
      rw [hsuc]
      constructor
      · rintro ((h | ⟨p, hp, ht', hpE⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inl hp, ht', hpE⟩
        · exact Or.inr ⟨⟨I, teb, tz, hl, ht, q2⟩, Or.inr rfl, h, hE⟩
      · rintro (h | ⟨p, hp | hp, ht', hpE⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨p, hp, ht', hpE⟩)
        · subst hp; exact Or.inr ht'
    · rw [hmem]
      exact frame_trans hfr1 (frame_update (RG N) (by simp) (by unfold RG; simp only; omega))
    · exact Lset_of_eq h51 (fun p hp => hlc _ (by have := l5_idx I teb tz hl ht p hp; omega)
        (by have := l5_idx I teb tz hl ht p hp; omega))
  · intro hc
    have hr0 : σ'.loc 0 ≠ 1 := by intro h; apply hc; simp [Cond.Holds, h23, h]
    have hE : ¬ ABatchE (localInstance D s) s I teb tz hl ht q2 := fun h => hr0 (hrE.mpr h)
    refine Ends.skip' ⟨hq1, ⟨hb1, hda1, ?_, hfr1⟩, h51⟩
    refine gtab_ext (fun t => ?_) hgt1
    constructor
    · rintro (h | ⟨p, hp, ht', hpE⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl hp, ht', hpE⟩
    · rintro (h | ⟨p, hp | hp, ht', hpE⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, ht', hpE⟩
      · subst hp; exact absurd hpE hE
end Body
end WSR.PU
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PU
open Light TwoMasterRoommates.Capped WSR
section Idx
variable {N : ℕ}
theorem l1_idx (I : ℤ) : ∀ p ∈ l1 I, 13 ≤ p.1 ∧ p.1 ≤ 13 := by
  intro p hp
  simp only [l1, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp; simp
theorem l2_idx (I : ℤ) (teb : Option (ActualEdge N)) : ∀ p ∈ l2 I teb, 13 ≤ p.1 ∧ p.1 ≤ 15 := by
  intro p hp
  simp only [l2, l1, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil] at hp
  rcases hp with h | h | h | h <;> first | (subst h; simp) | exact absurd h id
theorem l3_idx (I : ℤ) (teb tz : Option (ActualEdge N)) :
    ∀ p ∈ l3 I teb tz, 13 ≤ p.1 ∧ p.1 ≤ 17 := by
  intro p hp
  simp only [l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil] at hp
  rcases hp with h | h | h | h | h | h <;> first | (subst h; simp) | exact absurd h id
theorem l4_idx (I : ℤ) (teb tz hl : Option (ActualEdge N)) :
    ∀ p ∈ l4 I teb tz hl, 13 ≤ p.1 ∧ p.1 ≤ 19 := by
  intro p hp
  simp only [l4, l3, l2, l1, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil] at hp
  rcases hp with h | h | h | h | h | h | h | h <;> first | (subst h; simp) | exact absurd h id
end Idx
theorem okl_w2 {lim : Limits} {N d : ℕ} (h : OkL lim N d 4) : (N : ℤ) + 2 ≤ lim.word := by
  have := (okl_word h).1
  nlinarith
section Levels
variable {lim : Limits} {P : Program} {d N : ℕ} {D : Instance ℤ N} {mem0 : ℕ → ℤ}
  {s : BatchState N} {S : BatchState N → Prop}
theorem loopQ_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (hI : -1 ≤ I ∧ I ≤ N)
    (A : Prm N → Prop) (σ : State)
    (hA : InvT D mem0 s S A σ ∧ Lset (l5 I teb tz hl ht) σ) :
    Ends lim P d loopQ σ (BQ N) (fun σ' => InvT D mem0 s S (fun p => A p ∨ C5 I teb tz hl ht p) σ' ∧
      Lset (l5 I teb tz hl ht) σ') := by
  have hw := okl_w2 hok
  have hout := rangeLoop (lim := lim) (P := P) (d := d) 22 eN1 (N + 1) (B6 N) body6
    (fun A σ => InvT D mem0 s S A σ ∧ Lset (l5 I teb tz hl ht) σ)
    (fun k p => p = ⟨I, teb, tz, hl, ht, k⟩) A
    (fun A σ a h => ⟨InvT_setv h.1 22 (by omega) (by omega) a,
      Lset_setv h.2 22 (fun p hp => by have := l5_idx I teb tz hl ht p hp; omega) a⟩)
    (fun A σ h => eN1_ok (base_vals h.1.1).1 hw)
    (by push_cast; omega)
    (fun k A σ hk hJ hx => body6_ok hok hWF hvs hC A σ I teb tz hl ht k hJ hx hk hI)
    hA
  unfold loopQ BQ
  refine Ends.mono hout le_rfl ?_
  rintro σ' ⟨h1, h2⟩
  refine ⟨InvT_ext h1 ?_, h2⟩
  funext p
  apply propext
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, by simp only; omega⟩
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
      rcases p with ⟨pI, pteb, ptz, phl, pht, pq⟩
      simp only at e1 e2 e3 e4 e5 e6
      exact Or.inr ⟨pq, by omega, by simp only [e1, e2, e3, e4, e5]⟩
theorem edgeLevel (hok : OkL lim N d 4) (x y : ℕ) (inner : Stmt) (Bi : ℕ) (L : List (ℕ × ℤ))
    (hx : 14 ≤ x) (hxy : x < y) (hy : y ≤ 21) (hL : ∀ p ∈ L, 13 ≤ p.1 ∧ p.1 < x)
    (Cin : Option (ActualEdge N) → Prm N → Prop) (Cout : Prm N → Prop)
    (hC : ∀ p, (∃ e, Cin e p) ↔ Cout p)
    (hinner : ∀ (A : Prm N → Prop) σ e, InvT D mem0 s S A σ →
      Lset (L ++ [(x, eU N e), (y, eV N e)]) σ →
      Ends lim P d inner σ Bi (fun σ' => InvT D mem0 s S (fun p => A p ∨ Cin e p) σ' ∧
        Lset (L ++ [(x, eU N e), (y, eV N e)]) σ'))
    (A : Prm N → Prop) (σ : State) (hA : InvT D mem0 s S A σ ∧ Lset L σ) :
    Ends lim P d (edgeLoop x y inner) σ (TE N Bi)
      (fun σ' => InvT D mem0 s S (fun p => A p ∨ Cout p) σ' ∧ Lset L σ') := by
  have hout := edgeLoop_ok (lim := lim) (P := P) (d := d) x y inner Bi
    (fun A σ => InvT D mem0 s S A σ ∧ Lset L σ) Cin A (by omega) (by omega) (by omega)
    (fun A σ h => (base_vals h.1.1).1)
    (fun A σ a h => ⟨InvT_setv h.1 x (by omega) (by omega) a,
      Lset_setv h.2 x (fun p hp => by have := hL p hp; omega) a⟩)
    (fun A σ a h => ⟨InvT_setv h.1 y (by omega) (by omega) a,
      Lset_setv h.2 y (fun p hp => by have := hL p hp; omega) a⟩)
    (fun A σ a h => ⟨InvT_setv h.1 23 (by omega) (by omega) a,
      Lset_setv h.2 23 (fun p hp => by have := hL p hp; omega) a⟩)
    (okl_w2 hok) ?_ hA
  · refine Ends.mono hout le_rfl ?_
    rintro σ' ⟨h1, h2⟩
    refine ⟨InvT_ext h1 ?_, h2⟩
    funext p
    apply propext
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ((hC p).mp h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ((hC p).mpr h)
  · intro A' σ e hJ hxe hye
    have hL' : Lset (L ++ [(x, eU N e), (y, eV N e)]) σ := by
      refine Lset_append.mpr ⟨hJ.2, fun p hp => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hxe
      · exact hye
    refine Ends.mono (hinner A' σ e hJ.1 hL') le_rfl ?_
    rintro σ' ⟨h1, h2⟩
    have h2' := Lset_append.mp h2
    refine ⟨?_, ?_, h1, h2'.1⟩
    · rw [hxe]; exact h2'.2 (x, eU N e) (by simp)
    · rw [hye]; exact h2'.2 (y, eV N e) (by simp)
theorem loopHT_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (I : ℤ) (teb tz hl : Option (ActualEdge N)) (hI : -1 ≤ I ∧ I ≤ N)
    (A : Prm N → Prop) (σ : State) (hA : InvT D mem0 s S A σ ∧ Lset (l4 I teb tz hl) σ) :
    Ends lim P d loopHT σ (B4 N) (fun σ' => InvT D mem0 s S (fun p => A p ∨ C4 I teb tz hl p) σ' ∧
      Lset (l4 I teb tz hl) σ') :=
  edgeLevel hok 20 21 loopQ (BQ N) (l4 I teb tz hl) (by omega) (by omega) (by omega)
    (fun p hp => by have := l4_idx I teb tz hl p hp; omega) (C5 I teb tz hl) (C4 I teb tz hl)
    (fun p => ⟨fun ⟨_, h1, h2, h3, h4, _, h6⟩ => ⟨h1, h2, h3, h4, h6⟩,
      fun ⟨h1, h2, h3, h4, h6⟩ => ⟨p.ht, h1, h2, h3, h4, rfl, h6⟩⟩)
    (fun A σ e hJ hL => loopQ_ok hok hWF hvs hC I teb tz hl e hI A σ ⟨hJ, hL⟩) A σ hA
theorem loopHL_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (I : ℤ) (teb tz : Option (ActualEdge N)) (hI : -1 ≤ I ∧ I ≤ N)
    (A : Prm N → Prop) (σ : State) (hA : InvT D mem0 s S A σ ∧ Lset (l3 I teb tz) σ) :
    Ends lim P d loopHL σ (B3 N) (fun σ' => InvT D mem0 s S (fun p => A p ∨ C3 I teb tz p) σ' ∧
      Lset (l3 I teb tz) σ') :=
  edgeLevel hok 18 19 loopHT (B4 N) (l3 I teb tz) (by omega) (by omega) (by omega)
    (fun p hp => by have := l3_idx I teb tz p hp; omega) (C4 I teb tz) (C3 I teb tz)
    (fun p => ⟨fun ⟨_, h1, h2, h3, _, h6⟩ => ⟨h1, h2, h3, h6⟩,
      fun ⟨h1, h2, h3, h6⟩ => ⟨p.hl, h1, h2, h3, rfl, h6⟩⟩)
    (fun A σ e hJ hL => loopHT_ok hok hWF hvs hC I teb tz e hI A σ ⟨hJ, hL⟩) A σ hA
theorem loopTZ_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (I : ℤ) (teb : Option (ActualEdge N)) (hI : -1 ≤ I ∧ I ≤ N)
    (A : Prm N → Prop) (σ : State) (hA : InvT D mem0 s S A σ ∧ Lset (l2 I teb) σ) :
    Ends lim P d loopTZ σ (B2 N) (fun σ' => InvT D mem0 s S (fun p => A p ∨ C2 I teb p) σ' ∧
      Lset (l2 I teb) σ') :=
  edgeLevel hok 16 17 loopHL (B3 N) (l2 I teb) (by omega) (by omega) (by omega)
    (fun p hp => by have := l2_idx I teb p hp; omega) (C3 I teb) (C2 I teb)
    (fun p => ⟨fun ⟨_, h1, h2, _, h6⟩ => ⟨h1, h2, h6⟩,
      fun ⟨h1, h2, h6⟩ => ⟨p.tz, h1, h2, rfl, h6⟩⟩)
    (fun A σ e hJ hL => loopHL_ok hok hWF hvs hC I teb e hI A σ ⟨hJ, hL⟩) A σ hA
theorem loopTEB_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (I : ℤ) (hI : -1 ≤ I ∧ I ≤ N)
    (A : Prm N → Prop) (σ : State) (hA : InvT D mem0 s S A σ ∧ Lset (l1 I) σ) :
    Ends lim P d loopTEB σ (B1 N) (fun σ' => InvT D mem0 s S (fun p => A p ∨ C1 I p) σ' ∧
      Lset (l1 I) σ') :=
  edgeLevel hok 14 15 loopTZ (B2 N) (l1 I) (by omega) (by omega) (by omega)
    (fun p hp => by have := l1_idx I p hp; omega) (C2 I) (C1 I)
    (fun p => ⟨fun ⟨_, h1, _, h6⟩ => ⟨h1, h6⟩,
      fun ⟨h1, h6⟩ => ⟨p.teb, h1, rfl, h6⟩⟩)
    (fun A σ e hJ hL => loopTZ_ok hok hWF hvs hC I e hI A σ ⟨hJ, hL⟩) A σ hA
theorem loopI_ok (hok : OkL lim N d 4) (hWF : DenseWF N D) (hvs : Valid N s) (hC : SpecChk P)
    (A : Prm N → Prop) (σ : State) (hA : InvT D mem0 s S A σ) :
    Ends lim P d loopI σ (BI N) (fun σ' => InvT D mem0 s S (fun p => A p ∨ C0 p) σ') := by
  have hw := okl_w2 hok
  have hout := rangeLoop (lim := lim) (P := P) (d := d) 13 (.var 0) N (B1 N) loopTEB
    (fun A σ => InvT D mem0 s S A σ) (fun k p => C1 (k : ℤ) p) A
    (fun A σ a h => InvT_setv h 13 (by omega) (by omega) a)
    (fun A σ h => ⟨trivial, (base_vals h.1).1⟩)
    (by omega)
    (fun k A σ hk hJ hx => by
      have hl1 : Lset (l1 (k : ℤ)) σ := by
        intro p hp
        simp only [l1, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact hx
      refine Ends.mono (loopTEB_ok hok hWF hvs hC (k : ℤ) ⟨by omega, by omega⟩ A σ ⟨hJ, hl1⟩)
        le_rfl ?_
      rintro σ' ⟨h1, h2⟩
      exact ⟨h2 (13, (k : ℤ)) (by simp [l1]), h1⟩)
    hA
  unfold loopI BI
  refine Ends.mono hout le_rfl ?_
  intro σ' h1
  refine InvT_ext h1 ?_
  funext p
  apply propext
  constructor
  · rintro (h | ⟨k, hk, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, h2⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p.I.toNat, by omega, by omega, h3⟩
end Levels
theorem TE_le {N Bi K e : ℕ} (h : Bi ≤ K * (N + 1) ^ e) :
    TE N Bi ≤ (K + 112) * (N + 1) ^ (e + 2) := by
  unfold TE
  simp only [forOv, eN1, Expr.cost]
  have hM : 1 ≤ N + 1 := by omega
  have hMe : 1 ≤ (N + 1) ^ e := Nat.one_le_pow _ _ (by omega)
  have hMM : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 2 + ((N + 1) * (1 + 1 + 1 + 7 + (1 + 1 + ((N + 1) * (1 + 1 + 1 + 7 + (Bi + 20)) +
      (1 + 1 + 1 + 3)))) + (1 + 1 + 1 + 3)) ≤ (N + 1) * (N + 1) * (Bi + 112) := by
    nlinarith
  have h2 : (N + 1) * (N + 1) * (Bi + 112) ≤ (N + 1) * (N + 1) * ((K + 112) * (N + 1) ^ e) := by
    apply Nat.mul_le_mul_left
    nlinarith
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring
theorem cost_le (N : ℕ) : eGT.cost + 1 + BI N ≤ TPUSH N := by
  have hMe : ∀ e, 1 ≤ (N + 1) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h6 : B6 N ≤ (2 ^ 46 + 1000) * (N + 1) ^ 7 := by
    unfold B6 TCHK; have := hMe 7; nlinarith
  have hQ : BQ N ≤ (2 ^ 46 + 1018) * (N + 1) ^ 8 := by
    unfold BQ
    simp only [forOv, eN1, Expr.cost]
    have := hMe 7
    have e8 : (N + 1) ^ 8 = (N + 1) * (N + 1) ^ 7 := by ring
    rw [e8]
    nlinarith
  have h4 : B4 N ≤ (2 ^ 46 + 1130) * (N + 1) ^ 10 := TE_le hQ
  have h3 : B3 N ≤ (2 ^ 46 + 1242) * (N + 1) ^ 12 := TE_le h4
  have h2 : B2 N ≤ (2 ^ 46 + 1354) * (N + 1) ^ 14 := TE_le h3
  have h1 : B1 N ≤ (2 ^ 46 + 1466) * (N + 1) ^ 16 := TE_le h2
  unfold BI TPUSH
  simp only [forOv, eGT, Expr.cost]
  have := hMe 16
  have e17 : (N + 1) ^ 17 = (N + 1) * (N + 1) ^ 16 := by ring
  rw [e17]
  nlinarith
theorem eGT_ok {lim : Limits} {N d : ℕ} {τ : State} (hok : OkL lim N d 4) (h0 : τ.loc 0 = N) :
    eGT.Safe lim τ ∧ eGT.val τ = GT N := by
  have hw := (okl_word hok).2.2
  have hG : (GT N : ℤ) = 52 * N + 40 + 8 * ((N + 4) * ((3 * N + 5) * (3 * N + 5))) := by
    unfold GT KMS KMSZ KB KM BASE; push_cast; ring
  have hn : (0 : ℤ) ≤ N := by positivity
  have hX : (3 * (N : ℤ) + 5) ≤ (3 * N + 5) * (3 * N + 5) := by nlinarith
  have hY1 : (3 * (N : ℤ) + 5) * (3 * N + 5) ≤ (N + 4) * ((3 * N + 5) * (3 * N + 5)) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ N + 3 by omega)
      (mul_nonneg (show (0 : ℤ) ≤ 3 * N + 5 by omega) (show (0 : ℤ) ≤ 3 * N + 5 by omega))]
  have hY2 : (N : ℤ) + 4 ≤ (N + 4) * ((3 * N + 5) * (3 * N + 5)) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ N + 4 by omega)
      (show (0 : ℤ) ≤ (3 * N + 5) * (3 * N + 5) - 1 by nlinarith)]
  simp only [eGT, Expr.Safe, Expr.val, Op.eval, h0]
  push_cast
  refine ⟨?_, by rw [hG] <;> ring⟩
  repeat' apply And.intro
  all_goals first
    | trivial
    | (push_cast; omega)
    | (rw [abs_of_nonneg (by positivity)]; nlinarith)
end WSR.PU
namespace WSR
open Light TwoMasterRoommates.Capped WSR.PU
theorem specPush_ok (P : Program) (hb : ∀ p ∈ progPush, P[p.1]? = some p.2) (hC : SpecChk P) :
    SpecPush P := by
  refine ⟨PU.pushBody, hb (iPush, PU.pushBody) (by simp [progPush]), ?_⟩
  intro lim d N D mem s S hok hda hWF hvs hgt
  unfold pushBody
  have h00 : (⟨frame (stArgs N s), mem⟩ : State).loc 0 = N := by simp [frame, stArgs]
  obtain ⟨hs, hv⟩ := eGT_ok hok h00
  refine Ends.mono (T := eGT.cost + 1 + BI N) (Ends.setK hs ?_) (cost_le N) (fun _ h => h)
  rw [hv]
  set σ1 : State := (⟨frame (stArgs N s), mem⟩ : State).setv 25 (GT N) with hσ1
  have hb0 : Lset (baseL N s) σ1 := by
    intro p hp
    simp only [baseL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hσ1, State.setv, frame, stArgs]
  have hinit : InvT D mem s S (fun _ => False) σ1 := by
    refine ⟨hb0, by simpa [hσ1, State.setv] using hda, ?_, fun a _ => by simp [hσ1, State.setv]⟩
    refine gtab_ext (fun t => ?_) (by simpa [hσ1, State.setv] using hgt)
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨p, hp, _⟩)
      · exact h
      · exact hp.elim
  refine Ends.mono (loopI_ok hok hWF hvs hC (fun _ => False) σ1 hinit) le_rfl ?_
  intro σ' h
  refine ⟨gtab_ext (fun t => ?_) h.2.2.1, h.2.2.2⟩
  constructor
  · rintro (h | ⟨p, _, ht, hE⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p.I, p.teb, p.tz, p.hl, p.ht, p.q2, ht, hE⟩
  · rintro (h | ⟨I, teb, tz, hl, ht, q2, ht', hE⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨I, teb, tz, hl, ht, q2⟩, Or.inr (abatch_range hWF hE), ht', hE⟩
end WSR


