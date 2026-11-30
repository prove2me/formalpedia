-- Prove2me | Definitions.hex_25.hex_05.Def_IMCEPTAS_Out
-- name    : IMCEPTAS_Out
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:51.803807+00:00
-- url     : https://prove2.me/theorems/25054930-9f6a-5778-91ef-b67f60144327
-- title:
--   EPTAS for interval Max-Cut: output procedures
-- statement:
--   The output procedures of the program of Theorem 1.1, with correctness and cost proofs in the `Light` language.
--
--   1. **OutCut**: writes the 0/1 array of the set that takes the first $y_g$ vertices of every group.
--   2. **ArgBis**: returns the best root entry $t$ among those that are finite and *eligible*, i.e. some number $z \le |Z|$ of rejected vertices brings $t+z$ within $\gamma n$ of $\lfloor n/2 \rfloor$.
--   3. **BisOut**: adds $z^\ast = \min(\lfloor n/2 \rfloor - t, |Z|)$ rejected vertices to the chosen set and then removes, respectively adds, vertices of smallest degree until the set has exactly $\lfloor n/2 \rfloor$ vertices, writing its 0/1 array.
--
--   Each runs in $O(n^2)$ steps. This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

namespace F7

@[simp] theorem F7_toNat_add (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

theorem F7_card_succ (Q : Fin n → Prop) (j : ℕ) (hj : j < n) :
    (Finset.univ.filter (fun u : Fin n => u.val < j + 1 ∧ Q u)).card =
      (Finset.univ.filter (fun u : Fin n => u.val < j ∧ Q u)).card +
        (if Q ⟨j, hj⟩ then 1 else 0) := by
  by_cases hq : Q ⟨j, hj⟩
  · rw [if_pos hq]
    have : (Finset.univ.filter (fun u : Fin n => u.val < j + 1 ∧ Q u)) =
        insert ⟨j, hj⟩ (Finset.univ.filter (fun u : Fin n => u.val < j ∧ Q u)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hu : u.val = j
        · left; exact Fin.ext hu
        · right; exact ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨by simp, hq⟩
        · exact ⟨by omega, h2⟩
    rw [this, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hq, add_zero]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hu
      have : u = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
      exact hq (this ▸ h2)
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem F7_card_lt_n (Q : Fin n → Prop) (j : ℕ) :
    (Finset.univ.filter (fun u : Fin n => u.val < j ∧ Q u)).card ≤ n := by
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem F7_card_all (Q : Fin n → Prop) :
    (Finset.univ.filter (fun u : Fin n => u.val < n ∧ Q u)) = Finset.univ.filter Q := by
  ext u; simp

theorem F7_addr {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) (x : ℕ)
    (hx : x < tbl0 n K b) : lim.Addr (x : ℤ) ∧ |(x : ℤ)| ≤ lim.word := by
  have h1 := hok.hword
  have h2 := hok.hspace
  push_cast at h1
  refine ⟨⟨by positivity, by omega⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have : (0 : ℤ) ≤ 2 ^ 20 * (n + q + 2) ^ 4 := by positivity
  omega

theorem F7_word {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) :
    ((2 ^ 20 * (n + q + 2) ^ 4 : ℕ) : ℤ) ≤ lim.word ∧ (tbl0 n K b : ℤ) ≤ lim.word := by
  have h1 := hok.hword
  have h2 := hok.hspace
  push_cast at h1 ⊢
  have : (0 : ℤ) ≤ 2 ^ 20 * (n + q + 2) ^ 4 := by positivity
  constructor <;> omega

theorem F7_small {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) (x : ℕ)
    (hx : x ≤ 1000 * (n + q + 2)) : |(x : ℤ)| ≤ lim.word := by
  have h1 := (F7_word hok).1
  rw [abs_of_nonneg (by positivity)]
  have : 1000 * (n + q + 2) ≤ 2 ^ 20 * (n + q + 2) ^ 4 := by
    have h3 : 1 ≤ (n + q + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc 1000 * (n + q + 2) ≤ 2 ^ 20 * (n + q + 2) := by omega
      _ = 2 ^ 20 * (n + q + 2) * 1 := by ring
      _ ≤ 2 ^ 20 * (n + q + 2) * (n + q + 2) ^ 3 := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  have : ((1000 * (n + q + 2) : ℕ) : ℤ) ≤ ((2 ^ 20 * (n + q + 2) ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast this
  have : (x : ℤ) ≤ ((1000 * (n + q + 2) : ℕ) : ℤ) := by exact_mod_cast hx
  omega

theorem F7_mem_groupOf (S : Setup n) (u v : Fin n) :
    u ∈ groupOf S v ↔ ¬ Rejected S u ∧ key S u = key S v := by
  simp [groupOf]

theorem F7_rep_mem (S : Setup n) (v : Fin n) (hv : ¬ Rejected S v) : rep S v ∈ groupOf S v := by
  have hne : (groupOf S v).Nonempty := ⟨v, (F7_mem_groupOf S v v).2 ⟨hv, rfl⟩⟩
  simp only [rep, dif_pos hne]
  exact Finset.min'_mem _ _

theorem F7_groupOf_eq (S : Setup n) (u v : Fin n) (h : key S u = key S v) :
    groupOf S u = groupOf S v := by
  ext w; simp [F7_mem_groupOf, h]

theorem F7_rep_eq_iff (S : Setup n) (u v : Fin n) (hu : ¬ Rejected S u) (hv : ¬ Rejected S v) :
    rep S u = rep S v ↔ key S u = key S v := by
  constructor
  · intro h
    have h1 := (F7_mem_groupOf S _ _).1 (F7_rep_mem S u hu)
    have h2 := (F7_mem_groupOf S _ _).1 (F7_rep_mem S v hv)
    rw [h] at h1
    exact h1.2.symm.trans h2.2
  · intro h
    have hne : (groupOf S v).Nonempty := ⟨v, (F7_mem_groupOf S v v).2 ⟨hv, rfl⟩⟩
    have hne' : (groupOf S u).Nonempty := ⟨u, (F7_mem_groupOf S u u).2 ⟨hu, rfl⟩⟩
    simp only [rep, dif_pos hne, dif_pos hne']
    congr 1
    exact F7_groupOf_eq S u v h

theorem F7_rep_groups (S : Setup n) (v : Fin n) (hv : ¬ Rejected S v) : rep S v ∈ groups S := by
  have hm := (F7_mem_groupOf S _ _).1 (F7_rep_mem S v hv)
  simp only [groups, Finset.mem_filter, Finset.mem_univ, true_and, IsGroupRep]
  refine ⟨hm.1, fun u hu => ?_⟩
  rw [F7_groupOf_eq S _ _ hm.2] at hu
  have hne : (groupOf S v).Nonempty := ⟨v, (F7_mem_groupOf S v v).2 ⟨hv, rfl⟩⟩
  simp only [rep, dif_pos hne]
  exact Finset.min'_le _ _ hu

noncomputable def cntF (S : Setup n) (j : ℕ) (g : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u.val < j ∧ (¬ Rejected S u ∧ (rep S u : ℕ) = g))).card

theorem F7_cnt_group (S : Setup n) (v : Fin n) (hv : ¬ Rejected S v) :
    cntF S v.val (rep S v) = ((groupOf S v).filter (fun u => u < v)).card := by
  unfold cntF
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, F7_mem_groupOf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, (F7_rep_eq_iff S u v h2 hv).1 (Fin.ext h3)⟩, h1⟩
  · rintro ⟨⟨h2, h3⟩, h1⟩
    exact ⟨h1, h2, congrArg Fin.val ((F7_rep_eq_iff S u v h2 hv).2 h3)⟩

theorem F7_cnt_succ (S : Setup n) (j : ℕ) (hj : j < n) (g : ℕ) :
    cntF S (j + 1) g = cntF S j g +
      (if ¬ Rejected S ⟨j, hj⟩ ∧ (rep S ⟨j, hj⟩ : ℕ) = g then 1 else 0) := by
  unfold cntF; convert F7_card_succ (fun u => ¬ Rejected S u ∧ (rep S u : ℕ) = g) j hj

theorem F7_cnt_zero (S : Setup n) (g : ℕ) : cntF S 0 g = 0 := by
  simp [cntF]

theorem F7_bit_rej (S : Setup n) (v : Fin n) :
    (bit (Rejected S v) = 1 ↔ Rejected S v) := by
  unfold bit; split_ifs with h <;> simp [h]

theorem F7_chosen_iff (S : Setup n) (y : Fin n → ℕ) (v : Fin n) :
    v ∈ chosenSet S y ↔ ¬ Rejected S v ∧
      ((groupOf S v).filter (fun u => u < v)).card < y (rep S v) := by
  simp [chosenSet]

theorem F7_safe2 {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) (a j : ℕ)
    (h : a + j < tbl0 n K b) :
    |(a : ℤ) + j| ≤ lim.word ∧ 0 ≤ (a : ℤ) + j ∧ (a : ℤ) + j < lim.space := by
  have := F7_addr hok (a + j) h
  push_cast at this
  exact ⟨this.2, this.1.1, this.1.2⟩

theorem F7_w1 {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) :
    (1000 : ℤ) ≤ lim.word := by
  have := F7_small hok 1000 (by omega)
  simp at this; exact this

def outCutStep : Stmt :=
  .ite (M (v 12 +' v 5) =' k 1) (.store (v 11 +' v 5) (k 0))
    (.set 15 (M (v 13 +' v 5)) ;;
     .ite (M (v 10 +' v 15) <' M (v 14 +' v 15)) (.store (v 11 +' v 5) (k 1))
       (.store (v 11 +' v 5) (k 0)) ;;
     .store (v 10 +' v 15) (M (v 10 +' v 15) +' k 1))

end F7

open F7

def bodyOutCut : Stmt :=
  .set 10 (k 3 +' v 0 *' k 26) ;; .set 11 (k 3 +' v 0 *' k 27) ;;
  .set 12 (k 3 +' v 0 *' k 10) ;; .set 13 (k 3 +' v 0 *' k 14) ;;
  .set 14 (k 3 +' v 0 *' k 18) ;;
  forL 5 (k 0) (v 0) (.store (v 10 +' v 5) (k 0)) ;;
  forL 5 (k 0) (v 0) outCutStep ;;
  .set 0 (v 11)

namespace F7

def OCLoc (n tt : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 10 = (vb n 24 : ℤ) ∧ σ.loc 11 = (vb n 25 : ℤ) ∧
  σ.loc 12 = (vb n 8 : ℤ) ∧ σ.loc 13 = (vb n 12 : ℤ) ∧ σ.loc 14 = (vb n 16 : ℤ) ∧
  σ.loc 16 = tt

theorem OCLoc_setv (n tt : ℕ) (σ : State) (h : OCLoc n tt σ) (a : ℤ) :
    OCLoc n tt (σ.setv 5 a) := by
  obtain ⟨h0, h10, h11, h12, h13, h14, h16⟩ := h
  simp [OCLoc, State.setv, h0, h10, h11, h12, h13, h14, h16]

def OCInv (tt : ℕ) (S : Setup n) (y : Fin n → ℕ) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  OCLoc n tt σ ∧ σ.loc 5 = j ∧
  (∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ.mem a = mem a) ∧
  (∀ g < n, σ.mem (vb n 24 + g) = cntF S j g) ∧
  (∀ u : Fin n, u.val < j → σ.mem (vb n 25 + u) = bit (u ∈ chosenSet S y))

theorem oc_step {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (y : Fin n → ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q)
    (hval : ArrP mem (vb n 16) (fun g => g ∈ groups S) (fun g => (y g : ℤ)))
    (tt j : ℕ) (hj : j < n) (σ : State) (hI : OCInv tt S y mem j σ) :
    Ends lim P d outCutStep σ 60
      (fun σ' => σ'.loc 5 = j ∧ OCInv tt S y mem (j + 1) (σ'.setv 5 (j + 1))) := by
  obtain ⟨hL, h5, hfr, hcnt, hout⟩ := hI
  obtain ⟨h0, h10, h11, h12, h13, h14, h16⟩ := hL
  set vj : Fin n := ⟨j, hj⟩ with hvj
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hrej : σ.mem (vb n 8 + j) = bit (Rejected S vj) := by
    rw [hfr _ (Or.inl (by unfold vb; omega))]; exact hst.rej vj
  have s12 := F7_safe2 hok (vb n 8) j (by unfold vb; omega)
  have s11 := F7_safe2 hok (vb n 25) j (by unfold vb; omega)
  have s13 := F7_safe2 hok (vb n 12) j (by unfold vb; omega)
  unfold outCutStep
  refine Ends.iteL (by simp [hw0, hw1, h12, h5, Limits.Addr, s12]) (by simp) ?_ ?_
  ·
    intro hc
    simp only [Cond.Holds, Expr.val, h12, h5, Op.eval, F7_toNat_add, hrej] at hc
    have hR : Rejected S vj := (F7_bit_rej S vj).1 (by exact_mod_cast hc)
    refine Ends.storeL (by simp [hw0, hw1, h11, h5, s11]) (by simp [hw0]) (by simp [hw0, hw1, h11, h5, Limits.Addr, s11])
      (by simp) ?_
    refine ⟨by simp [h5], ?_⟩
    refine ⟨OCLoc_setv n tt _ ⟨h0, h10, h11, h12, h13, h14, h16⟩ _, by simp [State.setv], ?_, ?_, ?_⟩
    · intro a ha
      simp only [State.setv_mem, State.setm_mem, Expr.val, h11, h5, Op.eval, F7_toNat_add]
      rw [Function.update_of_ne (by unfold vb at ha ⊢; omega)]
      exact hfr a ha
    · intro g hg
      simp only [State.setv_mem, State.setm_mem, Expr.val, h11, h5, Op.eval, F7_toNat_add]
      rw [Function.update_of_ne (by unfold vb; omega), hcnt g hg, F7_cnt_succ S j hj g]
      simp [hR, vj]
    · intro u hu
      simp only [State.setv_mem, State.setm_mem, Expr.val, h11, h5, Op.eval, F7_toNat_add]
      by_cases hu' : u.val = j
      · have : u = vj := Fin.ext hu'
        subst this
        rw [Function.update_self]
        simp [bit, F7_chosen_iff, hR]
      · rw [Function.update_of_ne (by omega)]
        exact hout u (by omega)
  ·
    intro hc
    simp only [Cond.Holds, Expr.val, h12, h5, Op.eval, F7_toNat_add, hrej] at hc
    have hR : ¬ Rejected S vj := fun h => hc (by simp [bit, h])
    have hrep : σ.mem (vb n 12 + j) = ((rep S vj : ℕ) : ℤ) := by
      rw [hfr _ (Or.inl (by unfold vb; omega))]; exact hst.rep vj hR
    set g : ℕ := (rep S vj : ℕ) with hg
    have hgn : g < n := (rep S vj).isLt
    have hgG := F7_rep_groups S vj hR
    have hcg : σ.mem (vb n 24 + g) = cntF S j g := hcnt g hgn
    have hyg : σ.mem (vb n 16 + g) = (y (rep S vj) : ℤ) := by
      rw [hfr _ (Or.inl (by unfold vb; omega))]; exact hval _ hgG
    have hcg' : cntF S j g = ((groupOf S vj).filter (fun u => u < vj)).card :=
      F7_cnt_group S vj hR
    have hcle : cntF S j g ≤ n := by unfold cntF; exact (Finset.card_le_univ _).trans (by simp)
    have s10 := F7_safe2 hok (vb n 24) g (by unfold vb; omega)
    have s14 := F7_safe2 hok (vb n 16) g (by unfold vb; omega)
    refine Ends.setB (by simp [hw0, hw1, h13, h5, Limits.Addr, s13]) (by simp) ?_
    simp only [Expr.val, h13, h5, Op.eval, F7_toNat_add, hrep]
    set σ1 := σ.setv 15 (g : ℤ) with hσ1
    have e5 : σ1.loc 5 = j := by simp [σ1, State.setv, h5]
    have e10 : σ1.loc 10 = (vb n 24 : ℤ) := by simp [σ1, State.setv, h10]
    have e11 : σ1.loc 11 = (vb n 25 : ℤ) := by simp [σ1, State.setv, h11]
    have e14 : σ1.loc 14 = (vb n 16 : ℤ) := by simp [σ1, State.setv, h14]
    have e15 : σ1.loc 15 = (g : ℤ) := by simp [σ1, State.setv]
    have em : σ1.mem = σ.mem := rfl
    have fin : ∀ (c : ℕ) (T : ℕ), (c : ℤ) = bit (vj ∈ chosenSet S y) → c ≤ 1 → 20 ≤ T →
        Ends lim P d (.store (v 11 +' v 5) (k c) ;;
          .store (v 10 +' v 15) (M (v 10 +' v 15) +' k 1)) σ1 T
          (fun σ' => σ'.loc 5 = j ∧ OCInv tt S y mem (j + 1) (σ'.setv 5 (j + 1))) := by
      intro c T hc hc1 hT
      refine Ends.storeB (by simp [hw0, hw1, e11, e5, s11]) (by simp; omega)
        (by simp [e11, e5, Limits.Addr, s11]) (by simp; omega) ?_
      have hne : vb n 24 + g ≠ vb n 25 + j := by unfold vb; omega
      refine Ends.storeL (by simp [hw0, hw1, e10, e15, s10]) ?_
        (by simp [e10, e15, Limits.Addr, s10]) (by simp; omega) ?_
      · simp only [Expr.Safe, Expr.val, State.setm_mem, State.setm_loc, e10, e15, Op.eval,
          F7_toNat_add, em]
        rw [e11, e5]
        simp only [F7_toNat_add]
        rw [Function.update_of_ne hne, hcg]
        have := F7_small hok (cntF S j g + 1) (by omega)
        push_cast at this
        simp [Limits.Addr, s10, hw1, this]
      · simp only [Expr.val, State.setm_mem, State.setm_loc, Op.eval, em]
        rw [e11, e5, e10, e15]
        simp only [F7_toNat_add]
        rw [Function.update_of_ne hne, hcg]
        have hL1 : OCLoc n tt σ1 := ⟨by simp [σ1, State.setv, h0], e10, e11,
          by simp [σ1, State.setv, h12], by simp [σ1, State.setv, h13], e14,
          by simp [σ1, State.setv, h16]⟩
        refine ⟨by simp [e5], OCLoc_setv n tt _ hL1 _, by simp [State.setv], ?_, ?_, ?_⟩
        · intro a ha
          simp only [State.setv_mem, State.setm_mem, em]
          rw [Function.update_of_ne (by unfold vb at ha ⊢; omega),
            Function.update_of_ne (by unfold vb at ha ⊢; omega)]
          exact hfr a ha
        · intro g' hg'
          simp only [State.setv_mem, State.setm_mem, em]
          rw [F7_cnt_succ S j hj g']
          by_cases hgg : g' = g
          · subst hgg
            rw [Function.update_self]
            simp [hR, vj, g]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by unfold vb; omega),
              hcnt g' hg']
            simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            simp
            intro _ h; exact hgg h.symm
        · intro u hu
          simp only [State.setv_mem, State.setm_mem, em]
          rw [Function.update_of_ne (by unfold vb; omega)]
          by_cases hu' : u.val = j
          · have : u = vj := Fin.ext hu'
            subst this
            rw [Function.update_self]
            exact hc
          · rw [Function.update_of_ne (by omega)]
            exact hout u (by omega)
    have hcard : (((groupOf S vj).filter (fun u => u < vj)).card : ℤ) = σ.mem (vb n 24 + g) := by
      rw [hcg, hcg']
    refine Ends.iteB (by simp [e10, e15, e14, Limits.Addr, s10, s14]) (by simp) ?_ ?_
    · intro hc'
      simp only [Cond.Holds, Expr.val, Op.eval] at hc'
      rw [e10, e15, e14] at hc'
      simp only [F7_toNat_add, em, hyg] at hc'
      refine fin 1 _ ?_ le_rfl (by simp)
      rw [← hcard] at hc'
      have : vj ∈ chosenSet S y := (F7_chosen_iff S y vj).2 ⟨hR, by exact_mod_cast hc'⟩
      simp [bit, this]
    · intro hc'
      simp only [Cond.Holds, Expr.val, Op.eval] at hc'
      rw [e10, e15, e14] at hc'
      simp only [F7_toNat_add, em, hyg] at hc'
      refine fin 0 _ ?_ (by omega) (by simp)
      rw [← hcard] at hc'
      have : vj ∉ chosenSet S y := fun h =>
        hc' (by exact_mod_cast ((F7_chosen_iff S y vj).1 h).2)
      simp [bit, this]

theorem F7_nq {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) :
    (1000 : ℤ) * (n + q + 2) ≤ lim.word := by
  have := F7_small hok (1000 * (n + q + 2)) le_rfl
  push_cast at this
  rw [abs_of_nonneg (by positivity)] at this
  exact this

def OCInv1 (tt : ℕ) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  OCLoc n tt σ ∧ σ.loc 5 = j ∧
  (∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ.mem a = mem a) ∧
  (∀ g < j, σ.mem (vb n 24 + g) = 0)

end F7

open F7

theorem specOutCut (P : Program) (hP : P[iOutCut]? = some bodyOutCut) : SpecOutCut P := by
  refine ⟨bodyOutCut, hP, ?_⟩
  intro lim d n K b p q S mem y hok hSb hθ hst hval
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  have hsq : 100 * n + 100 ≤ 100 * (n + 1) ^ 2 := by nlinarith
  unfold bodyOutCut
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp; omega) ?_
  refine Ends.forB 0 n 5 (fun j σ => OCInv1 (n := n) 0 mem j σ) (by simp [hw0]) (by simp) (Nat.zero_le _)
    (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, by simp [State.setv], by simp [State.setv], by simp⟩
    simp [OCLoc, State.setv, Function.update_apply, frame, stdArgs, vb]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rintro j σ - hj ⟨hL, h5, -⟩
    exact ⟨h5, by simp, by simp [hL.1]⟩
  · rintro j σ - hj ⟨hL, h5, hfr, hz⟩
    obtain ⟨h0, h10, h11, h12, h13, h14, h16⟩ := hL
    have s10 := F7_safe2 hok (vb n 24) j (by unfold vb; omega)
    refine Ends.storeL (by simp [h10, h5, s10]) (by simp [hw0]) (by simp [h10, h5, Limits.Addr, s10])
      (by simp) ?_
    refine ⟨by simp [h5], OCLoc_setv n 0 _ ⟨h0, h10, h11, h12, h13, h14, h16⟩ _, by simp [State.setv],
      ?_, ?_⟩
    · intro a ha
      simp only [State.setv_mem, State.setm_mem, Expr.val, h10, h5, Op.eval, F7_toNat_add]
      rw [Function.update_of_ne (by unfold vb at ha ⊢; omega)]
      exact hfr a ha
    · intro g hg
      simp only [State.setv_mem, State.setm_mem, Expr.val, h10, h5, Op.eval, F7_toNat_add]
      by_cases hgj : g = j
      · subst hgj; simp
      · rw [Function.update_of_ne (by omega)]; exact hz g (by omega)
  · simp [forOv]
    omega
  · intro σ hI
    obtain ⟨hL, h5, hfr, hz⟩ := hI
    refine Ends.forB 0 n 60 (fun j σ => OCInv 0 S y mem j σ) (by simp [hw0]) (by simp) (Nat.zero_le _)
      (by omega) ?_ ?_ ?_ ?_ ?_
    · refine ⟨OCLoc_setv n 0 _ hL _, by simp [State.setv], fun a ha => hfr a ha, ?_, ?_⟩
      · intro g hg; simp [F7_cnt_zero, hz g hg]
      · intro u hu; omega
    · rintro j σ - hj ⟨hL, h5, -⟩
      exact ⟨h5, by simp, by simp [hL.1]⟩
    · intro j σ _ hj hI
      exact oc_step hok S y mem hst hval 0 j hj σ hI
    · simp [forOv]
      omega
    · intro σ hI
      obtain ⟨hL, h5, hfr, hcnt, hout⟩ := hI
      refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
      refine ⟨by simp [hL.2.2.1], ?_, ?_⟩
      · intro u; simpa using hout u u.isLt
      · intro a ha
        simp only [List.mem_singleton, forall_eq] at ha
        exact hfr a ha

namespace F7

theorem F7_gsize_pos (S : Setup n) (g : Fin n) (hg : g ∈ groups S) : 0 < gsize S g := by
  simp only [groups, Finset.mem_filter, Finset.mem_univ, true_and, IsGroupRep] at hg
  exact Finset.card_pos.2 ⟨g, (F7_mem_groupOf S g g).2 ⟨hg.1, rfl⟩⟩

theorem F7_recent_groups (S : Setup n) (C : ℕ) (g : Fin n) (hg : g ∈ recList S C) :
    g ∈ groups S := by
  simp only [recList, Finset.mem_sort, recent, Finset.mem_filter] at hg
  exact hg.1

theorem F7_idxOf_zero (S : Setup n) (γ : ℝ) (L : List (Fin n)) (hL : ∀ g ∈ L, g ∈ groups S) :
    idxOf S γ L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    simp only [idxOf]
    rw [ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))]
    have := F7_gsize_pos S g (hL g (List.mem_cons_self))
    simp only [ddig]
    rw [if_neg (by omega)]
    simp

theorem F7_tidx_root (S : Setup n) (γ : ℝ) : tidx S γ 1 (fun _ => 0) = 0 :=
  F7_idxOf_zero S γ _ (fun g hg => F7_recent_groups S 1 g hg)

theorem F7_nRows_pos (S : Setup n) (γ : ℝ) (C : ℕ) : 1 ≤ nRows S γ C := by
  unfold nRows
  apply Nat.one_le_iff_ne_zero.2
  rw [Ne, List.prod_eq_zero_iff]
  simp only [List.mem_map, not_exists, not_and]
  intro g _ h
  have : (Dset S γ g).Nonempty := ⟨gsize S g, Finset.mem_insert_self _ _⟩
  exact (Finset.card_pos.2 this).ne' h

theorem F7_boundary_zero (S : Setup n) (γ : ℝ) (C : ℕ) : IsBoundary S γ C (fun _ => 0) := by
  intro g _
  simp [Dset]

theorem F7_W_le (S : Setup n) (C : ℕ) : W S C ≤ n := by
  unfold W
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem F7_val_nonneg (S : Setup n) (T : Finset (Fin n)) :
    0 ≤ val S 1 T (fun _ => 0) := by
  unfold val
  apply add_nonneg (by positivity)
  apply Finset.sum_nonneg; intro g _
  apply Finset.sum_nonneg; intro w _
  split_ifs <;> simp

theorem F7_F_root (S : Setup n) (γ : ℝ) (t : ℕ) :
    F S γ 1 (fun _ => 0) t = ⊥ ∨ ∃ z : ℤ, 0 ≤ z ∧ F S γ 1 (fun _ => 0) t = (z : WithBot ℤ) := by
  rcases h : F S γ 1 (fun _ => 0) t with _ | z
  · left; rfl
  · right
    refine ⟨z, ?_, rfl⟩
    have hm := Finset.mem_of_max h
    simp only [Finset.mem_image] at hm
    obtain ⟨T, -, hT⟩ := hm
    rw [← hT]; exact F7_val_nonneg S T

theorem F7_bigM_pos (n : ℕ) : 1 ≤ bigM n := Nat.one_le_two_pow

theorem F7_root {n K b : ℕ} (S : Setup n) (γ : ℝ) (mem : ℕ → ℤ) (hK : K = 8 * bigM n)
    (htab : TablesMem mem n K b S γ) :
    tbl0 n K b ≤ (mem (cb n K 6 + 1)).toNat ∧ 0 ≤ mem (cb n K 6 + 1) ∧
    (mem (cb n K 6 + 1)).toNat + (W S 1 + 1) ≤ tbl0 n K b + tableTotal S γ ∧
    ∀ t ≤ W S 1, mem ((mem (cb n K 6 + 1)).toNat + t) = enc (F S γ 1 (fun _ => 0) t) := by
  have h1K : 1 < K := by have := F7_bigM_pos n; omega
  obtain ⟨h1, h2, h3, h4⟩ := htab 1 le_rfl h1K
  refine ⟨h1, h2, ?_, ?_⟩
  · have := F7_nRows_pos S γ 1
    have : 1 * (W S 1 + 1) ≤ nRows S γ 1 * (W S 1 + 1) := Nat.mul_le_mul_right _ this
    omega
  · intro t ht
    have := h4 (fun _ => 0) (F7_boundary_zero S γ 1) t ht
    rw [F7_tidx_root] at this
    simpa using this

def edist (h zc t : ℕ) : ℕ := if h ≤ t then t - h else if h - t ≤ zc then 0 else h - t - zc

theorem F7_elig (S : Setup n) (p q t : ℕ) :
    Eligible S p q t ↔ 16 * q * edist (n / 2) (Z S).card t ≤ p * n := by
  unfold Eligible edist
  constructor
  · rintro ⟨z, hz, h⟩
    refine le_trans (Nat.mul_le_mul_left _ ?_) h
    split_ifs <;> omega
  · intro h
    split_ifs at h with h1 h2
    · exact ⟨0, Nat.zero_le _, by
        have : Int.natAbs ((t : ℤ) + (0 : ℕ) - (n / 2 : ℕ)) = t - n / 2 := by omega
        rw [this]; exact h⟩
    · exact ⟨n / 2 - t, h2, by
        have : Int.natAbs ((t : ℤ) + (n / 2 - t : ℕ) - (n / 2 : ℕ)) = 0 := by omega
        rw [this]; simp⟩
    · exact ⟨(Z S).card, le_rfl, by
        have : Int.natAbs ((t : ℤ) + ((Z S).card : ℕ) - (n / 2 : ℕ)) = n / 2 - t - (Z S).card := by
          omega
        rw [this]; exact h⟩

def BestV (Fr : ℕ → WithBot ℤ) (El : ℕ → Prop) (W1 j : ℕ) (l11 l12 : ℤ) : Prop :=
  (l11 = -1 ∧ ∀ t < j, t ≤ W1 → El t → Fr t = ⊥) ∨
  (∃ bt : ℕ, bt < j ∧ l12 = bt ∧ bt ≤ W1 ∧ El bt ∧ Fr bt ≠ ⊥ ∧ l11 = enc (Fr bt) ∧
    ∀ t < j, t ≤ W1 → El t → Fr t ≤ Fr bt)

theorem F7_enc_bot (z : WithBot ℤ) (hz : z = ⊥ ∨ ∃ a : ℤ, 0 ≤ a ∧ z = (a : WithBot ℤ)) :
    (z = ⊥ ↔ enc z < 0) := by
  rcases hz with h | ⟨a, ha, h⟩ <;> subst h <;> simp [enc] <;> omega

theorem F7_enc_le (z w : WithBot ℤ) (hz : z = ⊥ ∨ ∃ a : ℤ, 0 ≤ a ∧ z = (a : WithBot ℤ))
    (hw' : w = ⊥ ∨ ∃ a : ℤ, 0 ≤ a ∧ w = (a : WithBot ℤ))
    (hw : w ≠ ⊥) : (z ≤ w ↔ enc z ≤ enc w) := by
  rcases hw' with h | ⟨c, hc, rfl⟩
  · exact absurd h hw
  rcases hz with h | ⟨a, ha, h⟩ <;> subst h
  · simp [enc]; omega
  · simp [enc]

theorem F7_best_init (Fr : ℕ → WithBot ℤ) (El : ℕ → Prop) (W1 : ℕ) (l12 : ℤ) :
    BestV Fr El W1 0 (-1) l12 := Or.inl ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩

theorem F7_best_take (Fr : ℕ → WithBot ℤ) (El : ℕ → Prop) (W1 j : ℕ) (l11 l12 : ℤ)
    (hFr : ∀ t, Fr t = ⊥ ∨ ∃ a : ℤ, 0 ≤ a ∧ Fr t = (a : WithBot ℤ))
    (hB : BestV Fr El W1 j l11 l12) (hj : j ≤ W1) (hel : El j) (hlt : l11 < enc (Fr j)) :
    BestV Fr El W1 (j + 1) (enc (Fr j)) j := by
  have hl11 : -1 ≤ l11 := by
    rcases hB with ⟨h, -⟩ | ⟨bt, -, -, -, -, hne, h, -⟩
    · omega
    · rw [h]; have := (F7_enc_bot _ (hFr bt)).not.1 hne; omega
  have hne : Fr j ≠ ⊥ := fun h => by
    have := (F7_enc_bot _ (hFr j)).1 h
    omega
  refine Or.inr ⟨j, by omega, rfl, hj, hel, hne, rfl, ?_⟩
  intro t ht htW hEt
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
  · rcases hB with ⟨-, h⟩ | ⟨bt, -, -, -, -, hbne, h11, hmax⟩
    · rw [h t ht' htW hEt]; exact bot_le
    · refine le_trans (hmax t ht' htW hEt) ?_
      rw [F7_enc_le _ _ (hFr bt) (hFr j) hne]; omega
  · exact le_rfl

theorem F7_best_keep (Fr : ℕ → WithBot ℤ) (El : ℕ → Prop) (W1 j : ℕ) (l11 l12 : ℤ)
    (hFr : ∀ t, Fr t = ⊥ ∨ ∃ a : ℤ, 0 ≤ a ∧ Fr t = (a : WithBot ℤ))
    (hB : BestV Fr El W1 j l11 l12) (hle : ¬ (El j ∧ l11 < enc (Fr j))) :
    BestV Fr El W1 (j + 1) l11 l12 := by
  rcases hB with ⟨h11, h⟩ | ⟨bt, hbt, h12, hbW, hbE, hbne, h11, hmax⟩
  · refine Or.inl ⟨h11, fun t ht htW hEt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
    · exact h t ht' htW hEt
    · have : ¬ (-1 < enc (Fr t)) := fun h' => hle ⟨hEt, h11 ▸ h'⟩
      exact (F7_enc_bot _ (hFr t)).2 (by omega)
  · refine Or.inr ⟨bt, by omega, h12, hbW, hbE, hbne, h11, fun t ht htW hEt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
    · exact hmax t ht' htW hEt
    · have : ¬ (l11 < enc (Fr t)) := fun h' => hle ⟨hEt, h'⟩
      rw [F7_enc_le _ _ (hFr t) (hFr bt) hbne]; omega

theorem F7_best_final (Fr : ℕ → WithBot ℤ) (El : ℕ → Prop) (W1 : ℕ) (l11 l12 : ℤ)
    (hB : BestV Fr El W1 (W1 + 1) l11 l12) (hex : ∃ t ≤ W1, El t ∧ Fr t ≠ ⊥) :
    ∃ t : ℕ, l12 = t ∧ t ≤ W1 ∧ El t ∧ Fr t ≠ ⊥ ∧ ∀ t' ≤ W1, El t' → Fr t' ≤ Fr t := by
  rcases hB with ⟨-, h⟩ | ⟨bt, -, h12, hbW, hbE, hbne, -, hmax⟩
  · obtain ⟨t, ht, hE, hne⟩ := hex
    exact absurd (h t (by omega) ht hE) hne
  · exact ⟨bt, h12, hbW, hbE, hbne, fun t' ht' hE => hmax t' (by omega) ht' hE⟩

def abElig : Stmt :=
  .ite (k 16 *' v 4 *' v 13 <' v 3 *' v 0 +' k 1)
    (.set 14 (M (v 9 +' v 5)) ;; .ite (v 11 <' v 14) (.set 11 (v 14) ;; .set 12 (v 5)) .skip)
    .skip

def abStep : Stmt :=
  .set 13 (v 8 -' v 5) ;;
  .ite (v 13 <' k 0) (.set 13 (k 0 -' v 13))
    (.ite (v 13 <' v 7 +' k 1) (.set 13 (k 0)) (.set 13 (v 13 -' v 7))) ;;
  abElig

def abTail : Stmt :=
  .set 9 (M (k 4 +' v 0 *' k 29 +' v 1 *' k 6)) ;;
  .set 10 (M (k 4 +' v 0 *' k 29 +' v 1 *' k 5)) ;;
  .set 11 (k 0 -' k 1) ;; .set 12 (k 0) ;;
  forL 5 (k 0) (v 10 +' k 1) abStep ;;
  .set 0 (v 12)

def abMain : Stmt :=
  .set 6 (k 3 +' v 0 *' k 10) ;; .set 7 (k 0) ;;
  forL 5 (k 0) (v 0) (.set 7 (v 7 +' M (v 6 +' v 5))) ;;
  .set 8 (k 0) ;;
  .while (k 2 *' v 8 +' k 2 <' v 0 +' k 1) (.set 8 (v 8 +' k 1)) ;;
  abTail

end F7

open F7

def bodyArgBis : Stmt := .ite (v 0 =' k 0) (.set 0 (k 0)) abMain

namespace F7

def ABLoc (n p q zc h W1 : ℕ) (tb : ℤ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧ σ.loc 7 = zc ∧ σ.loc 8 = h ∧ σ.loc 9 = tb ∧
    σ.loc 10 = W1

theorem ABLoc_setv {n p q zc h W1 : ℕ} {tb : ℤ} (σ : State) (hL : ABLoc n p q zc h W1 tb σ)
    (x : ℕ) (hx : x = 5 ∨ 11 ≤ x) (a : ℤ) : ABLoc n p q zc h W1 tb (σ.setv x a) := by
  obtain ⟨h0, h3, h4, h7, h8, h9, h10⟩ := hL
  have hne : ∀ y, y < 11 → y ≠ 5 → (σ.setv x a).loc y = σ.loc y := by
    intro y hy hy5
    simp only [State.setv_loc]
    rw [Function.update_of_ne (by omega)]
  exact ⟨by rw [hne 0 (by omega) (by omega)]; exact h0, by rw [hne 3 (by omega) (by omega)]; exact h3,
    by rw [hne 4 (by omega) (by omega)]; exact h4, by rw [hne 7 (by omega) (by omega)]; exact h7,
    by rw [hne 8 (by omega) (by omega)]; exact h8, by rw [hne 9 (by omega) (by omega)]; exact h9,
    by rw [hne 10 (by omega) (by omega)]; exact h10⟩

noncomputable def Fr (S : Setup n) (p q : ℕ) (t : ℕ) : WithBot ℤ := F S (gam p q) 1 (fun _ => 0) t

def ABInv (S : Setup n) (p q : ℕ) (mem : ℕ → ℤ) (tb : ℤ) (j : ℕ) (σ : State) : Prop :=
  ABLoc n p q (Z S).card (n / 2) (W S 1) tb σ ∧ σ.loc 5 = j ∧ σ.mem = mem ∧
    BestV (Fr S p q) (Eligible S p q) (W S 1) j (σ.loc 11) (σ.loc 12)

theorem F7_edist_le (h zc t N : ℕ) (hh : h ≤ N) (ht : t ≤ N) : edist h zc t ≤ N := by
  unfold edist; split_ifs <;> omega

theorem F7_toNat_addz (a : ℤ) (j : ℕ) (ha : 0 ≤ a) : (a + (j : ℤ)).toNat = a.toNat + j := by
  omega

theorem F7_space {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) :
    (lim.space : ℤ) ≤ lim.word := by
  have h1 := hok.hword
  push_cast at h1
  have : (0 : ℤ) ≤ 2 ^ 20 * (n + q + 2) ^ 4 := by positivity
  omega

theorem F7_sq_aux (N : ℕ) (h : 1 ≤ N) : 16 * (N * N) + 1 ≤ 2 ^ 20 * N ^ 4 := by
  have h2 : N * N ≤ N ^ 4 := by
    calc N * N = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h)
      _ = N ^ 4 := by ring
  have h3 : 1 ≤ N * N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [this]; omega

theorem ab_elig {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (mem : ℕ → ℤ) (tb : ℤ) (htb0 : 0 ≤ tb)
    (htbS : tb.toNat + (W S 1 + 1) ≤ lim.space)
    (hroot : ∀ t ≤ W S 1, mem (tb.toNat + t) = enc (Fr S p q t))
    (j : ℕ) (hj : j ≤ W S 1) (σ : State) (hI : ABInv S p q mem tb j σ)
    (h13 : σ.loc 13 = edist (n / 2) (Z S).card j) :
    Ends lim P d abElig σ 25
      (fun σ' => σ'.loc 5 = j ∧ ABInv S p q mem tb (j + 1) (σ'.setv 5 (j + 1))) := by
  obtain ⟨hL, h5, hm, hB⟩ := hI
  have hL' := hL
  obtain ⟨h0, h3, h4, h7, h8, h9, h10⟩ := hL'
  have hW := F7_W_le S 1
  have he := F7_edist_le (n / 2) (Z S).card j (n + q + 2) (by omega) (by omega)
  have hpq := hok.hpq
  have hw := F7_nq hok
  have hw1 := F7_w1 hok
  have hword := (F7_word hok).1
  have hsp := hok.hspace
  have hsw := F7_space hok
  have hsq : ((16 * ((n + q + 2) * (n + q + 2)) + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast F7_sq_aux (n + q + 2) (by omega)) hword
  have hqe : q * edist (n / 2) (Z S).card j ≤ (n + q + 2) * (n + q + 2) :=
    Nat.mul_le_mul (by omega) he
  have hpn : p * n ≤ (n + q + 2) * (n + q + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hqe' : ((q * edist (n / 2) (Z S).card j : ℕ) : ℤ) ≤ ((n + q + 2) * (n + q + 2) : ℕ) := by
    exact_mod_cast hqe
  have hpn' : ((p * n : ℕ) : ℤ) ≤ ((n + q + 2) * (n + q + 2) : ℕ) := by exact_mod_cast hpn
  push_cast at hsq hqe' hpn'
  have hFr : ∀ t, Fr S p q t = ⊥ ∨ ∃ a : ℤ, 0 ≤ a ∧ Fr S p q t = (a : WithBot ℤ) :=
    fun t => F7_F_root S (gam p q) t
  have hqe0 : (0 : ℤ) ≤ (q : ℤ) * (edist (n / 2) (Z S).card j : ℤ) := by positivity
  have hpn0 : (0 : ℤ) ≤ (p : ℤ) * (n : ℤ) := by positivity
  have hcond : (k 16 *' v 4 *' v 13 <' v 3 *' v 0 +' k 1).Holds σ ↔ Eligible S p q j := by
    rw [F7_elig]
    simp only [Cond.Holds, Expr.val, Op.eval, h4, h13, h3, h0]
    norm_cast
    omega
  unfold abElig
  refine Ends.iteL ?_ (by simp) ?_ ?_
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h4, h13, h3, h0, abs_le, Nat.cast_ofNat, Nat.cast_one]
    refine ⟨⟨⟨by push_cast; omega, trivial, by constructor <;> linarith⟩, trivial,
      by constructor <;> linarith⟩, ⟨trivial, trivial, by constructor <;> linarith⟩,
      by push_cast; omega, by constructor <;> linarith⟩
  · intro hc
    have hel := hcond.1 hc
    have hval : mem (tb.toNat + j) = enc (Fr S p q j) := hroot j hj
    refine Ends.setB ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, h9, h5, Limits.Addr, abs_le]
      refine ⟨⟨trivial, trivial, by constructor <;> omega⟩, by omega, by omega⟩
    simp only [Expr.val, Op.eval, h9, h5, F7_toNat_addz tb j htb0, hm, hval]
    generalize hσ1 : σ.setv 14 (enc (Fr S p q j)) = σ1
    have e11 : σ1.loc 11 = σ.loc 11 := by rw [← hσ1]; simp [State.setv]
    have e12 : σ1.loc 12 = σ.loc 12 := by rw [← hσ1]; simp [State.setv]
    have e14 : σ1.loc 14 = enc (Fr S p q j) := by rw [← hσ1]; simp [State.setv]
    have e5 : σ1.loc 5 = j := by rw [← hσ1]; simp [State.setv, h5]
    have em1 : σ1.mem = mem := by rw [← hσ1]; simp [hm]
    have hL1 : ABLoc n p q (Z S).card (n / 2) (W S 1) tb σ1 := hσ1 ▸ ABLoc_setv σ hL 14 (by omega) _
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, e11, e14] at hc2
      refine Ends.setB (by simp) (by simp) ?_
      refine Ends.setL (by simp) (by simp) ?_
      simp only [Expr.val, e14]
      refine ⟨by simp [State.setv, e5], ?_, by simp [State.setv], by simp [em1], ?_⟩
      · exact ABLoc_setv _ (ABLoc_setv _ (ABLoc_setv _ hL1 11 (by omega) _) 12 (by omega) _) 5
          (by omega) _
      · have e5' : (σ1.setv 11 (enc (Fr S p q j))).loc 5 = j := by simp [State.setv, e5]
        have := F7_best_take (Fr S p q) (Eligible S p q) (W S 1) j _ _ hFr hB hj hel hc2
        simpa [State.setv, e5', e5] using this
    · intro hc2
      simp only [Cond.Holds, Expr.val, e11, e14] at hc2
      refine Ends.skip' ⟨e5, ?_, by simp [State.setv], by simp [em1], ?_⟩
      · exact ABLoc_setv _ hL1 5 (by omega) _
      · have := F7_best_keep (Fr S p q) (Eligible S p q) (W S 1) j _ _ hFr hB
          (fun h => hc2 h.2)
        rw [← e11, ← e12] at this
        simpa [State.setv] using this
  · intro hc
    have hel : ¬ Eligible S p q j := fun h => hc (hcond.2 h)
    refine Ends.skip' ⟨h5, ABLoc_setv _ hL 5 (by omega) _, by simp [State.setv], by simp [hm], ?_⟩
    have := F7_best_keep (Fr S p q) (Eligible S p q) (W S 1) j _ _ hFr hB (fun h => hel h.1)
    simpa [State.setv] using this

theorem ABInv_setv {S : Setup n} {p q : ℕ} {mem : ℕ → ℤ} {tb : ℤ} {j : ℕ} (σ : State)
    (hI : ABInv S p q mem tb j σ) (x : ℕ) (hx : 13 ≤ x) (a : ℤ) :
    ABInv S p q mem tb j (σ.setv x a) := by
  obtain ⟨hL, h5, hm, hB⟩ := hI
  have e11 : (σ.setv x a).loc 11 = σ.loc 11 := by
    simp only [State.setv_loc]; rw [Function.update_of_ne (by omega)]
  have e12 : (σ.setv x a).loc 12 = σ.loc 12 := by
    simp only [State.setv_loc]; rw [Function.update_of_ne (by omega)]
  have e5 : (σ.setv x a).loc 5 = σ.loc 5 := by
    simp only [State.setv_loc]; rw [Function.update_of_ne (by omega)]
  exact ⟨ABLoc_setv σ hL x (by omega) a, e5.trans h5, hm, e11 ▸ e12 ▸ hB⟩

theorem ab_step {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (mem : ℕ → ℤ) (tb : ℤ) (htb0 : 0 ≤ tb)
    (htbS : tb.toNat + (W S 1 + 1) ≤ lim.space)
    (hroot : ∀ t ≤ W S 1, mem (tb.toNat + t) = enc (Fr S p q t))
    (j : ℕ) (hj : j ≤ W S 1) (σ : State) (hI : ABInv S p q mem tb j σ) :
    Ends lim P d abStep σ 43
      (fun σ' => σ'.loc 5 = j ∧ ABInv S p q mem tb (j + 1) (σ'.setv 5 (j + 1))) := by
  have hI' := hI
  obtain ⟨⟨h0, h3, h4, h7, h8, h9, h10⟩, h5, hm, hB⟩ := hI'
  have hW := F7_W_le S 1
  have hw := F7_nq hok
  have hzc : (Z S).card ≤ n := by
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  unfold abStep
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  refine Ends.setB (by simp [h8, h5, abs_le]; constructor <;> omega) (by simp) ?_
  rw [show (v 8 -' v 5).val σ = ((n / 2 : ℕ) : ℤ) - (j : ℤ) by simp [h8, h5]]
  have ea : ∀ x, x ≠ 13 → (σ.setv 13 (((n / 2 : ℕ) : ℤ) - (j : ℤ))).loc x = σ.loc x := by
    intro x hx; simp only [State.setv_loc]; rw [Function.update_of_ne hx]
  have e13 : (σ.setv 13 (((n / 2 : ℕ) : ℤ) - (j : ℤ))).loc 13 = (n / 2 : ℕ) - (j : ℤ) := by
    simp [State.setv]
  have hIa := ABInv_setv σ hI 13 le_rfl (((n / 2 : ℕ) : ℤ) - (j : ℤ))
  refine Ends.iteB (by simp [hw0]) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, e13, Nat.cast_ofNat, Nat.cast_zero] at hc
    refine Ends.setB (by simp [e13, abs_le]; constructor <;> omega) (by simp) ?_
    refine Ends.mono (ab_elig hok S mem tb htb0 htbS hroot j hj _
      (ABInv_setv _ hIa 13 le_rfl _) ?_) (by simp) (fun _ h => h)
    simp only [State.setv_loc, Function.update_self, Expr.val, e13, Op.eval]
    unfold edist; split_ifs <;> push_cast <;> omega
  · intro hc
    simp only [Cond.Holds, Expr.val, e13, Nat.cast_ofNat, Nat.cast_zero] at hc
    refine Ends.iteB (by simp [ea 7 (by omega), h7, abs_le, hw0]; constructor <;> omega)
      (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, e13, Op.eval, ea 7 (by omega), h7] at hc2
      refine Ends.setB (by simp [hw0]) (by simp) ?_
      refine Ends.mono (ab_elig hok S mem tb htb0 htbS hroot j hj _
        (ABInv_setv _ hIa 13 le_rfl _) ?_) (by simp) (fun _ h => h)
      simp only [State.setv_loc, Function.update_self, Expr.val]
      unfold edist; split_ifs <;> push_cast <;> omega
    · intro hc2
      simp only [Cond.Holds, Expr.val, e13, Op.eval, ea 7 (by omega), h7] at hc2
      refine Ends.setB (by simp [e13, ea 7 (by omega), h7, abs_le]; constructor <;> omega)
        (by simp) ?_
      refine Ends.mono (ab_elig hok S mem tb htb0 htbS hroot j hj _
        (ABInv_setv _ hIa 13 le_rfl _) ?_) (by simp) (fun _ h => h)
      simp only [State.setv_loc, Function.update_self, Expr.val, e13, Op.eval, ea 7 (by omega), h7]
      unfold edist; split_ifs <;> push_cast <;> omega

noncomputable def rejC (S : Setup n) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u.val < j ∧ Rejected S u)).card

theorem rejC_succ (S : Setup n) (j : ℕ) (hj : j < n) :
    rejC S (j + 1) = rejC S j + (if Rejected S ⟨j, hj⟩ then 1 else 0) := by
  unfold rejC; convert F7_card_succ (Rejected S) j hj

theorem rejC_le (S : Setup n) (j : ℕ) : rejC S j ≤ n := by
  unfold rejC; exact (Finset.card_le_univ _).trans (by simp)

theorem rejC_n (S : Setup n) : rejC S n = (Z S).card := by
  unfold rejC Z; congr 1; ext u; simp

theorem F7_rej_step (S : Setup n) (j : ℕ) (hj : j < n) :
    (rejC S j : ℤ) + bit (Rejected S ⟨j, hj⟩) = (rejC S (j + 1) : ℤ) := by
  rw [rejC_succ S j hj]; unfold bit; split_ifs <;> simp

def ABI1 (S : Setup n) (K p q : ℕ) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧ σ.loc 5 = j ∧
    σ.loc 6 = (vb n 8 : ℤ) ∧ σ.loc 7 = rejC S j ∧ σ.mem = mem

def ABI2 (S : Setup n) (K p q : ℕ) (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧
    σ.loc 7 = (Z S).card ∧ σ.loc 8 = i ∧ σ.mem = mem

def ABPost (S : Setup n) (p q : ℕ) (mem : ℕ → ℤ) (σ' : State) : Prop :=
  ∃ t : ℕ, σ'.loc 0 = t ∧ t ≤ W S 1 ∧ Eligible S p q t ∧
    F S (gam p q) 1 (fun _ => 0) t ≠ ⊥ ∧
    (∀ t' ≤ W S 1, Eligible S p q t' →
      F S (gam p q) 1 (fun _ => 0) t' ≤ F S (gam p q) 1 (fun _ => 0) t) ∧
    σ'.mem = mem

theorem ab_tail {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (mem : ℕ → ℤ) (hspace : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    (hst : StructMem mem n K S p q) (htab : TablesMem mem n K b S (gam p q))
    (hex : ∃ t ≤ W S 1, Eligible S p q t ∧ F S (gam p q) 1 (fun _ => 0) t ≠ ⊥)
    (σ : State) (hI : ABI2 S K p q mem (n / 2) σ) (T : ℕ) (hT : 53 * n + 100 ≤ T) :
    Ends lim P d abTail σ T (ABPost S p q mem) := by
  obtain ⟨g0, g1, g3, g4, g7, g8, gm⟩ := hI
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsw := F7_space hok
  have htw := (F7_word hok).2
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  have hsp' := hok.hspace
  have hK := hok.hK
  have h1K : 1 < K := by have := F7_bigM_pos n; omega
  have hW := F7_W_le S 1
  obtain ⟨hr1, hr2, hr3, hr4⟩ := F7_root S (gam p q) mem hK htab
  set tb := mem (cb n K 6 + 1) with htb
  have htbS : tb.toNat + (W S 1 + 1) ≤ lim.space := by omega
  have hroot : ∀ t ≤ W S 1, mem (tb.toNat + t) = enc (Fr S p q t) := hr4
  have a9 : ((4 : ℤ) + (n : ℤ) * 29 + (K : ℤ) * 6) = ((cb n K 6 + 1 : ℕ) : ℤ) := by
    unfold cb; push_cast; ring
  have a10 : ((4 : ℤ) + (n : ℤ) * 29 + (K : ℤ) * 5) = ((cb n K 5 + 1 : ℕ) : ℤ) := by
    unfold cb; push_cast; ring
  have hc6 : cb n K 6 + 1 < tbl0 n K b := by unfold cb; omega
  have hc5 : cb n K 5 + 1 < tbl0 n K b := by unfold cb; omega
  have htw' : (3 + 29 * n + 8 * K + 2 * b + 8 : ℤ) ≤ lim.word := by
    rw [hsp] at htw; push_cast at htw; exact htw
  have hsp'' : ((cb n K 6 + 1 : ℕ) : ℤ) < lim.space ∧ ((cb n K 5 + 1 : ℕ) : ℤ) < lim.space := by
    constructor <;> push_cast <;> omega
  have hwc : mem (cb n K 5 + 1) = (W S 1 : ℤ) := hst.wc 1 le_rfl h1K
  unfold abTail
  refine Ends.setB ?_ (by simp; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, g0, g1, Nat.cast_ofNat, a9, Limits.Addr, abs_le]
    constructorm* _ ∧ _ <;> first | trivial | omega
  simp only [Expr.val, Op.eval, g0, g1, Nat.cast_ofNat, a9, Int.toNat_natCast, gm]
  rw [← htb]
  have q0 : (σ.setv 9 tb).loc 0 = n := by simp [State.setv, g0]
  have q1 : (σ.setv 9 tb).loc 1 = K := by simp [State.setv, g1]
  refine Ends.setB ?_ (by simp; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, q0, q1, Nat.cast_ofNat, a10, Limits.Addr, abs_le]
    constructorm* _ ∧ _ <;> first | trivial | omega
  simp only [Expr.val, Op.eval, q0, q1, Nat.cast_ofNat, a10, Int.toNat_natCast, State.setv_mem,
    gm, hwc]
  refine Ends.setB (by simp [abs_le]; omega) (by simp; omega) ?_
  refine Ends.setB (by simp [hw0]) (by simp; omega) ?_
  refine Ends.forB 0 (W S 1 + 1) 43 (fun j σ => ABInv S p q mem tb j σ) (by simp [hw0])
    (by simp) (Nat.zero_le _) (by push_cast; omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, by simp [State.setv], by simp [State.setv, gm], ?_⟩
    · simp [ABLoc, State.setv, Function.update_apply, g0, g3, g4, g7, g8]
    · have := F7_best_init (Fr S p q) (Eligible S p q) (W S 1) 0
      simpa [State.setv] using this
  · rintro j σ - hj ⟨⟨f0, f3, f4, f7, f8, f9, f10⟩, f5, -⟩
    exact ⟨f5, by simp [f10, abs_le]; constructor <;> omega, by simp [f10]⟩
  · intro j σ _ hj hI
    exact ab_step hok S mem tb hr2 htbS hroot j (by omega) σ hI
  · simp [forOv]; omega
  · rintro σ ⟨hL, f5, fm, hB⟩
    refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
    obtain ⟨t, h12, htW, hel, hne, hmax⟩ := F7_best_final _ _ _ _ _ hB
      (by obtain ⟨t, ht, he, hne⟩ := hex; exact ⟨t, ht, he, hne⟩)
    exact ⟨t, by simp [h12], htW, hel, hne, hmax, by simp [fm]⟩

end F7

open F7

theorem specArgBis (P : Program) (hP : P[iArgBis]? = some bodyArgBis) : SpecArgBis P := by
  refine ⟨bodyArgBis, hP, ?_⟩
  intro lim d n K b p q S mem hok hSb hθ hspace hst htab hex
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  have hsp' := hok.hspace
  have hsq : 200 * n + 100 ≤ 100 * (n + 1) ^ 2 := by nlinarith
  have hW := F7_W_le S 1
  have hzc : (Z S).card ≤ n := by rw [← rejC_n]; exact rejC_le S n
  unfold bodyArgBis
  refine Ends.iteL (by simp [hw0]) (by simp; omega) ?_ ?_
  · intro hc
    simp [frame, stdArgs] at hc
    subst hc
    refine Ends.setL (by simp [hw0]) (by simp) ?_
    obtain ⟨t, ht, he, hne⟩ := hex
    have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨0, by simp, Nat.zero_le _, he, hne, fun t' ht' _ => ?_, rfl⟩
    have : t' = 0 := by omega
    subst this; exact le_rfl
  intro hc
  simp [frame, stdArgs] at hc
  have hn1 : 1 ≤ n := by omega
  unfold abMain
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega)
    (by simp; omega) ?_
  refine Ends.setB (by simp [hw0]) (by simp; omega) ?_
  refine Ends.forB 0 n 7 (fun j σ => ABI1 S K p q mem j σ) (by simp [hw0]) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · simp [ABI1, State.setv, Function.update_apply, frame, stdArgs, vb, rejC]
    ring
  · rintro j σ - hj ⟨h0, -, -, -, h5, -⟩
    exact ⟨h5, by simp, by simp [h0]⟩
  · rintro j σ - hj ⟨h0, h1, h3, h4, h5, h6, h7, hm⟩
    have s6 := F7_safe2 hok (vb n 8) j (by unfold vb; omega)
    have hrj : mem (vb n 8 + j) = bit (Rejected S ⟨j, hj⟩) := hst.rej ⟨j, hj⟩
    have hrl := rejC_le S (j + 1)
    have hstep := F7_rej_step S j hj
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, h6, h5, h7, hm, F7_toNat_add, hrj, Limits.Addr]
      refine ⟨trivial, ⟨⟨trivial, trivial, s6.1⟩, s6.2.1, s6.2.2⟩, ?_⟩
      rw [hstep, abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, h6, h5, h7, hm, F7_toNat_add, hrj, hstep]
      refine ⟨by simp [State.setv, h5], ?_⟩
      simp [ABI1, State.setv, h0, h1, h3, h4, h6, hm]
  · simp [forOv]; omega
  · rintro σ ⟨h0, h1, h3, h4, h5, h6, h7, hm⟩
    rw [rejC_n] at h7
    refine Ends.setB (by simp [hw0]) (by simp [forOv]; omega) ?_
    refine Ends.whileB (fun i σ => ABI2 S K p q mem i σ) (n / 2) 4 ?_ (by simp [forOv]; omega)
      ?_ ?_
    · simp [ABI2, State.setv, h0, h1, h3, h4, h7, hm]
    · rintro i σ hi ⟨g0, g1, g3, g4, g7, g8, gm⟩
      refine ⟨?_, by simp [g8, g0]; omega, ?_⟩
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, g8, g0, abs_le, Nat.cast_ofNat]
        constructorm* _ ∧ _ <;> first | trivial | omega
      refine Ends.setL (by simp [g8, abs_le]; constructor <;> omega) (by simp) ?_
      simp [ABI2, State.setv, g0, g1, g3, g4, g7, g8, gm]
    · rintro σ hI2
      obtain ⟨g0, g1, g3, g4, g7, g8, gm⟩ := hI2
      refine ⟨?_, by simp [g8, g0]; omega, ?_⟩
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, g8, g0, abs_le, Nat.cast_ofNat]
        constructorm* _ ∧ _ <;> first | trivial | omega
      exact ab_tail hok S mem hspace hst htab hex σ ⟨g0, g1, g3, g4, g7, g8, gm⟩ _
        (by simp [forOv]; omega)

namespace F7

def bisP0 : Stmt :=
  .set 16 (v 5) ;;
  .set 10 (k 3 +' v 0 *' k 26) ;; .set 11 (k 3 +' v 0 *' k 27) ;;
  .set 12 (k 3 +' v 0 *' k 10) ;; .set 13 (k 3 +' v 0 *' k 14) ;;
  .set 14 (k 3 +' v 0 *' k 18) ;;
  forL 5 (k 0) (v 0) (.store (v 10 +' v 5) (k 0)) ;;
  forL 5 (k 0) (v 0) outCutStep

theorem bis_p0 {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (y : Fin n → ℕ) (mem : ℕ → ℤ) (t : ℕ) (hst : StructMem mem n K S p q)
    (hval : ArrP mem (vb n 16) (fun g => g ∈ groups S) (fun g => (y g : ℤ))) :
    Ends lim P d bisP0 ⟨frame (stdArgs n K b p q ++ [(t : ℤ)]), mem⟩ (81 * n + 50)
      (OCInv t S y mem n) := by
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  unfold bisP0
  refine Ends.setB (by simp) (by simp) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
  refine Ends.forB 0 n 5 (fun j σ => OCInv1 (n := n) t mem j σ) (by simp [hw0]) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, by simp [State.setv], by simp [State.setv], by simp⟩
    simp [OCLoc, State.setv, Function.update_apply, frame, stdArgs, vb]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rintro j σ - hj ⟨hL, h5, -⟩
    exact ⟨h5, by simp, by simp [hL.1]⟩
  · rintro j σ - hj ⟨hL, h5, hfr, hz⟩
    obtain ⟨h0, h10, h11, h12, h13, h14, h16⟩ := hL
    have s10 := F7_safe2 hok (vb n 24) j (by unfold vb; omega)
    refine Ends.storeL (by simp [h10, h5, s10]) (by simp [hw0])
      (by simp [h10, h5, Limits.Addr, s10]) (by simp) ?_
    refine ⟨by simp [h5], OCLoc_setv n t _ ⟨h0, h10, h11, h12, h13, h14, h16⟩ _,
      by simp [State.setv], ?_, ?_⟩
    · intro a ha
      simp only [State.setv_mem, State.setm_mem, Expr.val, h10, h5, Op.eval, F7_toNat_add]
      rw [Function.update_of_ne (by unfold vb at ha ⊢; omega)]
      exact hfr a ha
    · intro g hg
      simp only [State.setv_mem, State.setm_mem, Expr.val, h10, h5, Op.eval, F7_toNat_add]
      by_cases hgj : g = j
      · subst hgj; simp
      · rw [Function.update_of_ne (by omega)]; exact hz g (by omega)
  · simp [forOv]; omega
  · intro σ hI
    obtain ⟨hL, h5, hfr, hz⟩ := hI
    refine Ends.mono (Ends.forL' (B := 60) 0 n (fun j σ => OCInv t S y mem j σ) (by simp [hw0])
      (by simp) (Nat.zero_le _) (by omega) ?_ ?_ ?_ le_rfl (fun _ h => h)) ?_ (fun _ h => h)
    · refine ⟨OCLoc_setv n t _ hL _, by simp [State.setv], fun a ha => hfr a ha, ?_, ?_⟩
      · intro g hg; simp [F7_cnt_zero, hz g hg]
      · intro u hu; omega
    · rintro j σ - hj ⟨hL, h5, -⟩
      exact ⟨h5, by simp, by simp [hL.1]⟩
    · intro j σ _ hj hI
      exact oc_step hok S y mem hst hval t j hj σ hI
    · simp [forOv]; omega

theorem OCLoc_setv' {n tt : ℕ} (σ : State) (h : OCLoc n tt σ) (x : ℕ)
    (hx : x ≠ 0 ∧ x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 16) (a : ℤ) :
    OCLoc n tt (σ.setv x a) := by
  obtain ⟨h0, h10, h11, h12, h13, h14, h16⟩ := h
  obtain ⟨x0, x10, x11, x12, x13, x14, x16⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [State.setv_loc] <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

def bisP1 : Stmt :=
  .set 22 (k 3 +' v 0 *' k 4) ;; .set 7 (k 0) ;;
  forL 5 (k 0) (v 0) (.set 7 (v 7 +' M (v 12 +' v 5))) ;;
  .set 8 (k 0) ;;
  .while (k 2 *' v 8 +' k 2 <' v 0 +' k 1) (.set 8 (v 8 +' k 1))

def BP1 (S : Setup n) (t : ℕ) (m : ℕ → ℤ) (σ : State) : Prop :=
  OCLoc n t σ ∧ σ.loc 7 = (Z S).card ∧ σ.loc 8 = (n / 2 : ℕ) ∧ σ.loc 22 = (vb n 2 : ℤ) ∧
    σ.mem = m

def BI1 (S : Setup n) (t : ℕ) (m : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  OCLoc n t σ ∧ σ.loc 5 = j ∧ σ.loc 7 = rejC S j ∧ σ.loc 22 = (vb n 2 : ℤ) ∧ σ.mem = m

def BI2 (S : Setup n) (t : ℕ) (m : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  OCLoc n t σ ∧ σ.loc 7 = (Z S).card ∧ σ.loc 8 = i ∧ σ.loc 22 = (vb n 2 : ℤ) ∧ σ.mem = m

theorem bis_p1 {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (σ : State) (hL : OCLoc n t σ)
    (hrej : ∀ u : Fin n, σ.mem (vb n 8 + u) = bit (Rejected S u)) :
    Ends lim P d bisP1 σ (30 * n + 30) (BP1 S t σ.mem) := by
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  have hzc : (Z S).card ≤ n := by rw [← rejC_n]; exact rejC_le S n
  have hL' := hL
  obtain ⟨h0, h10, h11, h12, h13, h14, h16⟩ := hL'
  unfold bisP1
  refine Ends.setB (by simp [h0, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
  refine Ends.setB (by simp [hw0]) (by simp) ?_
  refine Ends.forB 0 n 7 (fun j σ' => BI1 S t σ.mem j σ') (by simp [hw0]) (by simp)
    (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨OCLoc_setv' _ (OCLoc_setv' _ (OCLoc_setv' _ hL 22 (by omega) _) 7 (by omega) _) 5
      (by omega) _, by simp [State.setv], by simp [State.setv, rejC], ?_, by simp [State.setv]⟩
    simp [State.setv, h0, vb]; ring
  · rintro j σ' - hj ⟨g, g5, -⟩
    exact ⟨g5, by simp, by simp [g.1]⟩
  · rintro j σ' - hj ⟨g, g5, g7, g22, gm⟩
    have s12 := F7_safe2 hok (vb n 8) j (by unfold vb; omega)
    have hrj : σ'.mem (vb n 8 + j) = bit (Rejected S ⟨j, hj⟩) := by rw [gm]; exact hrej ⟨j, hj⟩
    have hrl := rejC_le S (j + 1)
    have hstep := F7_rej_step S j hj
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g.2.2.2.1, g5, g7, F7_toNat_add, hrj, Limits.Addr]
      refine ⟨trivial, ⟨⟨trivial, trivial, s12.1⟩, s12.2.1, s12.2.2⟩, ?_⟩
      rw [hstep, abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, g.2.2.2.1, g5, g7, F7_toNat_add, hrj, hstep]
      refine ⟨by simp [State.setv, g5], ?_⟩
      refine ⟨OCLoc_setv' _ (OCLoc_setv' _ g 7 (by omega) _) 5 (by omega) _,
        by simp [State.setv], by simp [State.setv], by simp [State.setv, g22],
        by simp [State.setv, gm]⟩
  · simp [forOv]; omega
  · rintro σ' ⟨g, g5, g7, g22, gm⟩
    rw [rejC_n] at g7
    refine Ends.setB (by simp [hw0]) (by simp [forOv]; omega) ?_
    refine Ends.mono (Ends.whileL (fun i σ'' => BI2 S t σ.mem i σ'') (n / 2) 4 ?_ le_rfl ?_ ?_)
      (by simp [forOv]; omega) (fun _ h => h)
    · exact ⟨OCLoc_setv' _ g 8 (by omega) _, by simp [State.setv, g7], by simp [State.setv],
        by simp [State.setv, g22], by simp [State.setv, gm]⟩
    · rintro i σ'' hi ⟨f, f7, f8, f22, fm⟩
      have f0 := f.1
      refine ⟨?_, by simp [f8, f0]; omega, ?_⟩
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, f8, f0, abs_le, Nat.cast_ofNat]
        constructorm* _ ∧ _ <;> first | trivial | omega
      refine Ends.setL (by simp [f8, abs_le]; constructor <;> omega) (by simp) ?_
      exact ⟨OCLoc_setv' _ f 8 (by omega) _, by simp [State.setv, f7], by simp [State.setv, f8],
        by simp [State.setv, f22], by simp [State.setv, fm]⟩
    · rintro σ'' ⟨f, f7, f8, f22, fm⟩
      have f0 := f.1
      refine ⟨?_, by simp [f8, f0]; omega, ⟨f, f7, f8, f22, fm⟩⟩
      simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, f8, f0, abs_le, Nat.cast_ofNat]
      constructorm* _ ∧ _ <;> first | trivial | omega

def bisP2 : Stmt :=
  .set 17 (v 8 -' v 16) ;; .ite (v 17 <' k 0) (.set 17 (k 0)) .skip ;;
  .ite (v 7 <' v 17) (.set 17 (v 7)) .skip

def BL (S : Setup n) (t : ℕ) (σ : State) : Prop :=
  OCLoc n t σ ∧ σ.loc 7 = (Z S).card ∧ σ.loc 8 = (n / 2 : ℕ) ∧ σ.loc 22 = (vb n 2 : ℤ) ∧
    σ.loc 17 = zStar S t

theorem BL_setv {S : Setup n} {t : ℕ} (σ : State) (h : BL S t σ) (x : ℕ)
    (hx : x = 5 ∨ x = 15 ∨ (18 ≤ x ∧ x ≤ 21)) (a : ℤ) : BL S t (σ.setv x a) := by
  obtain ⟨g, g7, g8, g22, g17⟩ := h
  refine ⟨OCLoc_setv' _ g x (by omega) a, ?_, ?_, ?_, ?_⟩ <;> simp only [State.setv_loc] <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

theorem BL_of_loc {S : Setup n} {t : ℕ} (σ σ' : State) (e : σ'.loc = σ.loc) (h : BL S t σ) :
    BL S t σ' := by
  unfold BL OCLoc at *; rw [e]; exact h

theorem bis_p2 {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (ht : t ≤ n) (m : ℕ → ℤ) (σ : State) (hI : BP1 S t m σ) :
    Ends lim P d bisP2 σ 20 (fun σ' => BL S t σ' ∧ σ'.mem = m) := by
  have hw := F7_nq hok
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hzc : (Z S).card ≤ n := by rw [← rejC_n]; exact rejC_le S n
  obtain ⟨g, g7, g8, g22, gm⟩ := hI
  have g16 := g.2.2.2.2.2.2
  unfold bisP2
  refine Ends.setB (by simp [g8, g16, abs_le]; constructor <;> omega) (by simp) ?_
  simp only [Expr.val, Op.eval, g8, g16]
  have e : ∀ (a : ℤ) (x : ℕ), x ≠ 17 → (σ.setv 17 a).loc x = σ.loc x := by
    intro a x hx; simp only [State.setv_loc]; rw [Function.update_of_ne hx]
  have fin : ∀ (a : ℤ), a = zStar S t → BL S t (σ.setv 17 a) ∧ (σ.setv 17 a).mem = m := by
    intro a ha
    refine ⟨⟨OCLoc_setv' _ g 17 (by omega) a, by rw [e a 7 (by omega), g7],
      by rw [e a 8 (by omega), g8], by rw [e a 22 (by omega), g22], by simp [State.setv, ha]⟩,
      by simp [gm]⟩
  have hz : zStar S t = min (n / 2 - t) (Z S).card := rfl
  refine Ends.iteB (by simp [hw0]) (by simp) ?_ ?_
  · intro hc
    simp [State.setv] at hc
    refine Ends.setB (by simp [hw0]) (by simp) ?_
    simp only [Expr.val, Nat.cast_zero, State.setv, Function.update_idem]
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hc2; simp [g7] at hc2; omega
    · intro _
      refine Ends.skip' ?_
      have := fin 0 (by rw [hz]; push_cast; omega)
      simpa [State.setv] using this
  · intro hc
    simp [State.setv] at hc
    refine Ends.skipB ?_
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hc2
      simp [State.setv, g7] at hc2
      refine Ends.setL (by simp) (by simp) ?_
      have := fin ((Z S).card) (by rw [hz]; push_cast; omega)
      simpa [State.setv, g7] using this
    · intro hc2
      simp [State.setv, g7] at hc2
      refine Ends.skip' ?_
      exact fin _ (by rw [hz]; push_cast; omega)

noncomputable def cntX (X : Finset (Fin n)) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u.val < j ∧ u ∈ X)).card

theorem cntX_succ (X : Finset (Fin n)) (j : ℕ) (hj : j < n) :
    cntX X (j + 1) = cntX X j + (if (⟨j, hj⟩ : Fin n) ∈ X then 1 else 0) := by
  unfold cntX; convert F7_card_succ (fun u => u ∈ X) j hj

theorem cntX_le (X : Finset (Fin n)) (j : ℕ) : cntX X j ≤ n := by
  unfold cntX; exact (Finset.card_le_univ _).trans (by simp)

theorem cntX_n (X : Finset (Fin n)) : cntX X n = X.card := by
  unfold cntX; congr 1; ext u; simp

theorem F7_Zfilter (S : Setup n) (v : Fin n) :
    ((Z S).filter (fun u => u < v)).card = rejC S v.val := by
  unfold rejC Z; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem F7_X0_rej (S : Setup n) (y : Fin n → ℕ) (z : ℕ) (v : Fin n) (hR : Rejected S v) :
    (v ∈ chosenSet S y ∪ firstRej S z ↔ rejC S v.val < z) := by
  have hZ : v ∈ Z S := by simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; exact hR
  have hnc : v ∉ chosenSet S y := fun h => ((F7_chosen_iff S y v).1 h).1 hR
  unfold firstRej
  rw [Finset.mem_union, Finset.mem_filter, F7_Zfilter]
  tauto

theorem F7_X0_ret (S : Setup n) (y : Fin n → ℕ) (z : ℕ) (v : Fin n) (hR : ¬ Rejected S v) :
    (v ∈ chosenSet S y ∪ firstRej S z ↔ v ∈ chosenSet S y) := by
  have hZ : v ∉ Z S := by simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]; exact hR
  unfold firstRej
  rw [Finset.mem_union, Finset.mem_filter]
  tauto

def addStep : Stmt :=
  .ite (M (v 12 +' v 5) =' k 1) (.ite (v 18 <' v 17) (.store (v 11 +' v 5) (k 1)) .skip) .skip ;;
  .ite (M (v 12 +' v 5) =' k 1) (.set 18 (v 18 +' k 1)) .skip ;;
  .set 19 (v 19 +' M (v 11 +' v 5))

def bisP3 : Stmt := .set 18 (k 0) ;; .set 19 (k 0) ;; forL 5 (k 0) (v 0) addStep

def BI3 (S : Setup n) (y : Fin n → ℕ) (t : ℕ) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  BL S t σ ∧ σ.loc 5 = j ∧ σ.loc 18 = rejC S j ∧
  σ.loc 19 = cntX (chosenSet S y ∪ firstRej S (zStar S t)) j ∧
  (∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ.mem a = mem a) ∧
  (∀ u : Fin n, σ.mem (vb n 25 + u) =
    bit (u ∈ if u.val < j then chosenSet S y ∪ firstRej S (zStar S t) else chosenSet S y))

theorem add_step {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (y : Fin n → ℕ) (t : ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q)
    (j : ℕ) (hj : j < n) (σ : State) (hI : BI3 S y t mem j σ) :
    Ends lim P d addStep σ 34
      (fun σ' => σ'.loc 5 = j ∧ BI3 S y t mem (j + 1) (σ'.setv 5 (j + 1))) := by
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  obtain ⟨hB, h5, h18, h19, hfr, hout⟩ := hI
  have hB' := hB
  obtain ⟨⟨h0, h10, h11, h12, h13, h14, h16⟩, h7, h8, h22, h17⟩ := hB'
  set X0 := chosenSet S y ∪ firstRej S (zStar S t) with hX0
  set vj : Fin n := ⟨j, hj⟩ with hvj
  have hrej : σ.mem (vb n 8 + j) = bit (Rejected S vj) := by
    rw [hfr _ (Or.inl (by unfold vb; omega))]; exact hst.rej vj
  have s12 := F7_safe2 hok (vb n 8) j (by unfold vb; omega)
  have s11 := F7_safe2 hok (vb n 25) j (by unfold vb; omega)
  have hrl := rejC_le S (j + 1)
  have hrl0 := rejC_le S j
  have hcx := cntX_le X0 (j + 1)
  have hne : ∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → a ≠ vb n 25 + j := by
    intro a ha; unfold vb at ha ⊢; omega

  have fin : ∀ (σ' : State) (T : ℕ), 7 ≤ T → BL S t σ' → σ'.loc 5 = j →
      σ'.loc 18 = rejC S (j + 1) → σ'.loc 19 = cntX X0 j →
      (∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ'.mem a = mem a) →
      (∀ u : Fin n, σ'.mem (vb n 25 + u) =
        bit (u ∈ if u.val < j + 1 then X0 else chosenSet S y)) →
      Ends lim P d (.set 19 (v 19 +' M (v 11 +' v 5))) σ' T
        (fun σ' => σ'.loc 5 = j ∧ BI3 S y t mem (j + 1) (σ'.setv 5 (j + 1))) := by
    intro σ' T hT gB g5 g18 g19 gfr gout
    have g11 := gB.1.2.2.1
    have hoj : σ'.mem (vb n 25 + j) = bit (vj ∈ X0) := by
      have := gout vj; simp only [vj] at this ⊢; rw [this]; simp
    have hval : (cntX X0 j : ℤ) + bit (vj ∈ X0) = (cntX X0 (j + 1) : ℤ) := by
      rw [cntX_succ X0 j hj]; unfold bit; split_ifs <;> simp
    refine Ends.setL ?_ (by simp; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g11, g5, g19, F7_toNat_add, hoj, Limits.Addr]
      refine ⟨trivial, ⟨⟨trivial, trivial, s11.1⟩, s11.2.1, s11.2.2⟩, ?_⟩
      rw [hval, abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, g11, g5, g19, F7_toNat_add, hoj, hval]
      refine ⟨by simp [State.setv, g5], BL_setv _ (BL_setv _ gB 19 (by omega) _) 5 (by omega) _,
        by simp [State.setv], by simp [State.setv, g18], by simp [State.setv, X0], ?_, ?_⟩
      · intro a ha; simpa using gfr a ha
      · intro u; simpa using gout u
  have hsame : ∀ u : Fin n, u.val ≠ j →
      bit (u ∈ if u.val < j + 1 then X0 else chosenSet S y) =
      bit (u ∈ if u.val < j then X0 else chosenSet S y) := by
    intro u hu
    by_cases h1 : u.val < j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  have hcj : σ.mem (vb n 25 + j) = bit (vj ∈ chosenSet S y) := by
    have := hout vj; simp only [vj] at this ⊢; rw [this]; simp
  unfold addStep
  refine Ends.iteB (by simp [h12, h5, Limits.Addr, s12, hw1]) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, h12, h5, Op.eval, F7_toNat_add, hrej] at hc
    have hR : Rejected S vj := (F7_bit_rej S vj).1 (by exact_mod_cast hc)
    have hnc : vj ∉ chosenSet S y := fun h => ((F7_chosen_iff S y vj).1 h).1 hR
    refine Ends.iteB (by simp) (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, h18, h17] at hc2
      have hin : vj ∈ X0 := (F7_X0_rej S y _ vj hR).2 (by exact_mod_cast hc2)
      refine Ends.storeB (by simp [h11, h5, s11]) (by simp [hw1]) (by simp [h11, h5, Limits.Addr, s11])
        (by simp) ?_
      simp only [Expr.val, h11, h5, Op.eval, F7_toNat_add]
      generalize hσ1 : σ.setm (vb n 25 + j) ((1 : ℕ) : ℤ) = σ1
      have e : σ1.loc = σ.loc := by rw [← hσ1]; rfl
      have em : σ1.mem = Function.update σ.mem (vb n 25 + j) 1 := by rw [← hσ1]; simp
      have hrej1 : σ1.mem (vb n 8 + j) = bit (Rejected S vj) := by
        rw [em, Function.update_of_ne (by unfold vb; omega), hrej]
      refine Ends.iteB (by simp [e, h12, h5, Limits.Addr, s12, hw1]) (by simp) ?_ ?_
      · intro _
        refine Ends.setB (by simp [e, h18, abs_le]; constructor <;> omega) (by simp) ?_
        refine fin _ _ (by simp) (BL_setv _ (BL_of_loc σ σ1 e hB) 18 (by omega) _)
          (by simp [State.setv, e, h5]) (by simp [State.setv, e, h18, rejC_succ S j hj, hR, vj])
          (by simp [State.setv, e, h19]) ?_ ?_
        · intro a ha; simp only [State.setv_mem, em]; rw [Function.update_of_ne (hne a ha)]
          exact hfr a ha
        · intro u
          simp only [State.setv_mem, em]
          by_cases hu : u.val = j
          · have : u = vj := Fin.ext hu
            subst this; rw [Function.update_self, if_pos (by simp [vj])]; simp [bit, hin]
          · rw [Function.update_of_ne (by omega), hsame u hu]; exact hout u
      · intro hc3
        simp only [Cond.Holds, Expr.val, e, h12, h5, Op.eval, F7_toNat_add, hrej1] at hc3
        exact absurd (by simp [bit, hR]) hc3
    · intro hc2
      simp only [Cond.Holds, Expr.val, h18, h17] at hc2
      have hnin : vj ∉ X0 := fun h => hc2 (by exact_mod_cast (F7_X0_rej S y _ vj hR).1 h)
      refine Ends.skipB ?_
      refine Ends.iteB (by simp [h12, h5, Limits.Addr, s12, hw1]) (by simp) ?_ ?_
      · intro _
        refine Ends.setB (by simp [h18, abs_le]; constructor <;> omega) (by simp) ?_
        refine fin _ _ (by simp) (BL_setv _ hB 18 (by omega) _)
          (by simp [State.setv, h5]) (by simp [State.setv, h18, rejC_succ S j hj, hR, vj])
          (by simp [State.setv, h19]) (fun a ha => by simpa using hfr a ha) ?_
        intro u
        simp only [State.setv_mem]
        by_cases hu : u.val = j
        · have : u = vj := Fin.ext hu
          subst this; rw [hcj, if_pos (by simp [vj])]; simp [bit, hnin, hnc]
        · rw [hsame u hu]; exact hout u
      · intro hc3
        simp only [Cond.Holds, Expr.val, h12, h5, Op.eval, F7_toNat_add, hrej] at hc3
        exact absurd (by simp [bit, hR]) hc3
  · intro hc
    simp only [Cond.Holds, Expr.val, h12, h5, Op.eval, F7_toNat_add, hrej] at hc
    have hR : ¬ Rejected S vj := fun h => hc (by simp [bit, h])
    refine Ends.skipB ?_
    refine Ends.iteB (by simp [h12, h5, Limits.Addr, s12, hw1]) (by simp) ?_ ?_
    · intro hc3
      simp only [Cond.Holds, Expr.val, h12, h5, Op.eval, F7_toNat_add, hrej] at hc3
      exact absurd hc3 hc
    · intro _
      refine Ends.skipB ?_
      refine fin _ _ (by simp) hB h5 (by simp [h18, rejC_succ S j hj, hR, vj]) h19 hfr ?_
      intro u
      by_cases hu : u.val = j
      · have : u = vj := Fin.ext hu
        subst this; rw [hcj, if_pos (by simp [vj]), F7_X0_ret S y _ vj hR]
      · rw [hsame u hu]; exact hout u

def BP3 (S : Setup n) (y : Fin n → ℕ) (t : ℕ) (mem : ℕ → ℤ) (σ : State) : Prop :=
  BL S t σ ∧ σ.loc 19 = (chosenSet S y ∪ firstRej S (zStar S t)).card ∧
  (∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ.mem a = mem a) ∧
  (∀ u : Fin n, σ.mem (vb n 25 + u) = bit (u ∈ chosenSet S y ∪ firstRej S (zStar S t)))

theorem bis_p3 {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (y : Fin n → ℕ) (t : ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q)
    (σ : State) (hB : BL S t σ) (hfr : ∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ.mem a = mem a)
    (hout : ∀ u : Fin n, σ.mem (vb n 25 + u) = bit (u ∈ chosenSet S y)) :
    Ends lim P d bisP3 σ (42 * n + 10) (BP3 S y t mem) := by
  have hw := F7_nq hok
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have h0 := hB.1.1
  unfold bisP3
  refine Ends.setB (by simp [hw0]) (by simp) ?_
  refine Ends.setB (by simp [hw0]) (by simp) ?_
  refine Ends.mono (Ends.forL' (B := 34) 0 n (fun j σ' => BI3 S y t mem j σ') (by simp [hw0])
    (by simp) (Nat.zero_le _) (by omega) ?_ ?_ ?_ le_rfl ?_) (by simp [forOv]; omega)
    (fun _ h => h)
  · refine ⟨BL_setv _ (BL_setv _ (BL_setv _ hB 18 (by omega) _) 19 (by omega) _) 5 (by omega) _,
      by simp [State.setv], by simp [State.setv, rejC], by simp [State.setv, cntX],
      fun a ha => by simpa using hfr a ha, fun u => by simpa using hout u⟩
  · rintro j σ' - hj ⟨g, g5, -⟩
    exact ⟨g5, by simp, by simp [g.1.1]⟩
  · intro j σ' _ hj hI
    exact add_step hok S y t mem hst j hj σ' hI
  · rintro σ' ⟨g, g5, g18, g19, gfr, gout⟩
    refine ⟨g, by rw [g19, cntX_n], gfr, fun u => by simpa using gout u⟩

def fmStep (f : ℕ) : Stmt :=
  .ite (M (v 11 +' v 5) =' k f)
    (.ite (M (v 22 +' v 5) <' v 21) (.set 20 (v 5) ;; .set 21 (M (v 22 +' v 5))) .skip) .skip

def findMin (f : ℕ) : Stmt := .set 20 (k 0) ;; .set 21 (v 0) ;; forL 5 (k 0) (v 0) (fmStep f)

def FMI (S : Setup n) (t : ℕ) (m : ℕ → ℤ) (s19 : ℤ) (Pf : Fin n → Prop) (j : ℕ) (σ : State) :
    Prop :=
  BL S t σ ∧ σ.loc 5 = j ∧ σ.loc 19 = s19 ∧ σ.mem = m ∧
  ((σ.loc 21 = n ∧ ∀ u : Fin n, u.val < j → ¬ Pf u) ∨
   (∃ bi : Fin n, bi.val < j ∧ σ.loc 20 = (bi : ℕ) ∧ σ.loc 21 = (S.ρ.graph.degree bi : ℤ) ∧
     Pf bi ∧ ∀ u : Fin n, u.val < j → Pf u → S.ρ.graph.degree bi ≤ S.ρ.graph.degree u))

theorem F7_deg_lt (S : Setup n) (u : Fin n) : S.ρ.graph.degree u < n := by
  have := S.ρ.graph.degree_lt_card_verts u
  simpa using this

theorem fm_step {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (m : ℕ → ℤ) (s19 : ℤ) (f : ℕ) (hf : f ≤ 1) (Pf : Fin n → Prop)
    (hP : ∀ u : Fin n, m (vb n 25 + u) = f ↔ Pf u)
    (hdeg : ∀ u : Fin n, m (vb n 2 + u) = (S.ρ.graph.degree u : ℤ))
    (j : ℕ) (hj : j < n) (σ : State) (hI : FMI S t m s19 Pf j σ) :
    Ends lim P d (fmStep f) σ 21
      (fun σ' => σ'.loc 5 = j ∧ FMI S t m s19 Pf (j + 1) (σ'.setv 5 (j + 1))) := by
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  obtain ⟨hB, h5, h19, hm, hS⟩ := hI
  have hB' := hB
  obtain ⟨⟨h0, h10, h11, h12, h13, h14, h16⟩, h7, h8, h22, h17⟩ := hB'
  set vj : Fin n := ⟨j, hj⟩ with hvj
  have s11 := F7_safe2 hok (vb n 25) j (by unfold vb; omega)
  have s22 := F7_safe2 hok (vb n 2) j (by unfold vb; omega)
  have hPj : σ.mem (vb n 25 + j) = f ↔ Pf vj := by rw [hm]; exact hP vj
  have hdj : σ.mem (vb n 2 + j) = (S.ρ.graph.degree vj : ℤ) := by rw [hm]; exact hdeg vj
  have hdl := F7_deg_lt S vj
  have hkeep : ∀ T, ¬ (Pf vj ∧ ((S.ρ.graph.degree vj : ℤ) < σ.loc 21)) →
      Ends lim P d .skip σ T
        (fun σ' => σ'.loc 5 = j ∧ FMI S t m s19 Pf (j + 1) (σ'.setv 5 (j + 1))) := by
    intro T hn
    refine Ends.skip' ⟨h5, BL_setv _ hB 5 (by omega) _, by simp [State.setv],
      by simp [State.setv, h19], by simp [hm], ?_⟩
    simp only [State.setv_loc]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rcases hS with ⟨h21, hno⟩ | ⟨bi, hbi, h20, h21, hPb, hmin⟩
    · left
      refine ⟨h21, fun u hu hPu => ?_⟩
      by_cases huj : u.val = j
      · have : u = vj := Fin.ext huj
        subst this; exact hn ⟨hPu, by rw [h21]; exact_mod_cast hdl⟩
      · exact hno u (by omega) hPu
    · right
      refine ⟨bi, by omega, h20, h21, hPb, fun u hu hPu => ?_⟩
      by_cases huj : u.val = j
      · have : u = vj := Fin.ext huj
        subst this
        have : ¬ ((S.ρ.graph.degree vj : ℤ) < S.ρ.graph.degree bi) := fun h => hn ⟨hPu, h21 ▸ h⟩
        exact_mod_cast not_lt.1 this
      · exact hmin u (by omega) hPu
  unfold fmStep
  refine Ends.iteL (by simp [h11, h5, Limits.Addr, s11]; omega) (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, h11, h5, Op.eval, F7_toNat_add] at hc
    have hPv : Pf vj := hPj.1 hc
    refine Ends.iteL (by simp [h22, h5, Limits.Addr, s22]) (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, h22, h5, Op.eval, F7_toNat_add, hdj] at hc2
      refine Ends.setB (by simp) (by simp) ?_
      refine Ends.setL (by simp [State.setv, h22, h5, Limits.Addr, s22]) (by simp) ?_
      refine ⟨by simp [State.setv, h5], BL_setv _ (BL_setv _ (BL_setv _ hB 20 (by omega) _) 21
        (by omega) _) 5 (by omega) _, by simp [State.setv], by simp [State.setv, h19],
        by simp [hm], ?_⟩
      right
      refine ⟨vj, by simp [vj], by simp [State.setv, h5, vj], ?_, hPv, ?_⟩
      · simp [State.setv, h22, h5, hdj]
      · intro u hu hPu
        by_cases huj : u.val = j
        · have : u = vj := Fin.ext huj
          subst this; exact le_rfl
        · rcases hS with ⟨h21, hno⟩ | ⟨bi, hbi, h20, h21, hPb, hmin⟩
          · exact absurd hPu (hno u (by omega))
          · rw [h21] at hc2
            have := hmin u (by omega) hPu
            have : S.ρ.graph.degree vj < S.ρ.graph.degree bi := by exact_mod_cast hc2
            omega
    · intro hc2
      simp only [Cond.Holds, Expr.val, h22, h5, Op.eval, F7_toNat_add, hdj] at hc2
      exact hkeep _ (fun h => hc2 h.2)
  · intro hc
    simp only [Cond.Holds, Expr.val, h11, h5, Op.eval, F7_toNat_add] at hc
    exact hkeep _ (fun h => hc (hPj.2 h.1))

theorem find_min {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (m : ℕ → ℤ) (s19 : ℤ) (f : ℕ) (hf : f ≤ 1) (Pf : Fin n → Prop)
    (hP : ∀ u : Fin n, m (vb n 25 + u) = f ↔ Pf u)
    (hdeg : ∀ u : Fin n, m (vb n 2 + u) = (S.ρ.graph.degree u : ℤ))
    (hex : ∃ u, Pf u) (σ : State) (hB : BL S t σ) (h19 : σ.loc 19 = s19) (hm : σ.mem = m) :
    Ends lim P d (findMin f) σ (29 * n + 10)
      (fun σ' => BL S t σ' ∧ σ'.loc 19 = s19 ∧ σ'.mem = m ∧ ∃ bi : Fin n,
        σ'.loc 20 = (bi : ℕ) ∧ Pf bi ∧
        ∀ u, Pf u → S.ρ.graph.degree bi ≤ S.ρ.graph.degree u) := by
  have hw := F7_nq hok
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have h0 := hB.1.1
  unfold findMin
  refine Ends.setB (by simp [hw0]) (by simp) ?_
  refine Ends.setB (by simp) (by simp) ?_
  refine Ends.mono (Ends.forL' (B := 21) 0 n (fun j σ' => FMI S t m s19 Pf j σ') (by simp [hw0])
    (by simp) (Nat.zero_le _) (by omega) ?_ ?_ ?_ le_rfl ?_) (by simp [forOv]; omega)
    (fun _ h => h)
  · refine ⟨BL_setv _ (BL_setv _ (BL_setv _ hB 20 (by omega) _) 21 (by omega) _) 5 (by omega) _,
      by simp [State.setv], by simp [State.setv, h19], by simp [hm], Or.inl ⟨?_, fun u hu => ?_⟩⟩
    · simp [State.setv, h0]
    · exact absurd hu (Nat.not_lt_zero _)
  · rintro j σ' - hj ⟨g, g5, -⟩
    exact ⟨g5, by simp, by simp [g.1.1]⟩
  · intro j σ' _ hj hI
    exact fm_step hok S t m s19 f hf Pf hP hdeg j hj σ' hI
  · rintro σ' ⟨g, g5, g19, gm, hS⟩
    refine ⟨g, g19, gm, ?_⟩
    rcases hS with ⟨-, hno⟩ | ⟨bi, -, h20, -, hPb, hmin⟩
    · obtain ⟨u, hu⟩ := hex; exact absurd hu (hno u u.isLt)
    · exact ⟨bi, h20, hPb, fun u hu => hmin u u.isLt hu⟩

def rmBody : Stmt := findMin 1 ;; .store (v 11 +' v 20) (k 0) ;; .set 19 (v 19 -' k 1)
def bisP4 : Stmt := .while (v 8 <' v 19) rmBody
def adBody : Stmt := findMin 0 ;; .store (v 11 +' v 20) (k 1) ;; .set 19 (v 19 +' k 1)
def bisP5 : Stmt := .while (v 19 <' v 8) adBody

def AdjM (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (X : Finset (Fin n)) (σ : State) : Prop :=
  BL S t σ ∧ (∀ a, a < vb n 24 ∨ vb n 24 + 2 * n ≤ a → σ.mem a = mem a) ∧
  (∀ u : Fin n, σ.mem (vb n 25 + u) = bit (u ∈ X)) ∧ σ.loc 19 = X.card

def RI (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (X0 : Finset (Fin n)) (i : ℕ) (σ : State) : Prop :=
  ∃ X : Finset (Fin n), AdjM S t mem X σ ∧ X.card + i = X0.card ∧ X ⊆ X0 ∧
    ∀ u ∈ X0 \ X, ∀ w ∈ X, S.ρ.graph.degree u ≤ S.ρ.graph.degree w

def AI (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (X1 : Finset (Fin n)) (i : ℕ) (σ : State) : Prop :=
  ∃ X : Finset (Fin n), AdjM S t mem X σ ∧ X.card = X1.card + i ∧ X1 ⊆ X ∧
    ∀ u ∈ X \ X1, ∀ w ∈ Finset.univ \ X, S.ρ.graph.degree u ≤ S.ρ.graph.degree w

theorem adj_store {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (X : Finset (Fin n)) (σ : State)
    (hA : AdjM S t mem X σ) (bi : Fin n) (h20 : σ.loc 20 = (bi : ℕ)) (c : ℕ) (hc : c ≤ 1)
    (X' : Finset (Fin n)) (hX' : ∀ u, u ∈ X' ↔ (if u = bi then c = 1 else u ∈ X))
    (o : Op) (hcard : o.eval (X.card : ℤ) 1 = X'.card) :
    Ends lim P d (.store (v 11 +' v 20) (k c) ;; .set 19 (.op o (v 19) (k 1))) σ 9
      (AdjM S t mem X') := by
  have hw := F7_nq hok
  have hw1 : (1 : ℤ) ≤ lim.word := by have := F7_w1 hok; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsp : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by simp [tbl0, upB]
  obtain ⟨hB, hfr, hout, h19⟩ := hA
  have h11 := hB.1.2.2.1
  have s11 := F7_safe2 hok (vb n 25) bi (by have := bi.isLt; unfold vb; omega)
  have hcl := (Finset.card_le_univ X').trans (by simp : (Finset.univ : Finset (Fin n)).card ≤ n)
  refine Ends.storeB (by simp [h11, h20, s11]) (by simp; omega) (by simp [h11, h20, Limits.Addr, s11])
    (by simp) ?_
  simp only [Expr.val, h11, h20, Op.eval, F7_toNat_add]
  refine Ends.setL ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, State.setm_loc, h19, Nat.cast_one, hcard]
    refine ⟨trivial, by omega, ?_⟩
    rw [abs_le]; constructor <;> omega
  · simp only [Expr.val, State.setm_loc, h19, Nat.cast_one, hcard]
    refine ⟨BL_setv _ (BL_of_loc σ _ rfl hB) 19 (by omega) _, ?_, ?_, by simp [State.setv]⟩
    · intro a ha
      simp only [State.setv_mem, State.setm_mem]
      rw [Function.update_of_ne (by have := bi.isLt; unfold vb at ha ⊢; omega)]
      exact hfr a ha
    · intro u
      simp only [State.setv_mem, State.setm_mem]
      by_cases hu : u = bi
      · subst hu
        rw [Function.update_self]
        have := hX' u; rw [if_pos rfl] at this
        unfold bit; interval_cases c <;> simp_all
      · rw [Function.update_of_ne (by intro h; exact hu (Fin.ext (by omega)))]
        have := hX' u; rw [if_neg hu] at this
        rw [hout u]; unfold bit; simp [this]

theorem rm_round {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q) (X0 : Finset (Fin n))
    (i : ℕ) (hi : i < X0.card - n / 2) (σ : State) (hI : RI S t mem X0 i σ) :
    (v 8 <' v 19).Safe lim σ ∧ (v 8 <' v 19).Holds σ ∧
      Ends lim P d rmBody σ (29 * n + 19) (RI S t mem X0 (i + 1)) := by
  obtain ⟨X, hA, hc, hsub, hdeg⟩ := hI
  have hA' := hA
  obtain ⟨hB, hfr, hout, h19⟩ := hA'
  have h8 := hB.2.2.1
  refine ⟨by simp, by simp [h8, h19]; omega, ?_⟩
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  unfold rmBody
  refine Ends.seqB (T₁ := 29 * n + 10) (by omega) ?_
  refine Ends.mono (find_min hok S t σ.mem (X.card : ℤ) 1 le_rfl (fun u => u ∈ X) ?_ ?_ hne
    σ hB h19 rfl) le_rfl ?_
  · intro u; rw [hout u]; unfold bit; split_ifs with h <;> simp [h]
  · intro u; rw [hfr _ (Or.inl (by have := u.isLt; unfold vb; omega))]; exact hst.deg u
  · rintro σ' ⟨gB, g19, gm, bi, g20, hbi, hmin⟩
    have hA1 : AdjM S t mem X σ' := ⟨gB, fun a ha => by rw [gm]; exact hfr a ha,
      fun u => by rw [gm]; exact hout u, g19⟩
    refine Ends.mono (adj_store hok S t mem X σ' hA1 bi g20 0 (by omega) (X.erase bi) ?_ .sub ?_)
      (by omega) ?_
    · intro u; by_cases hu : u = bi <;> simp [hu]
    · simp [Op.eval, Finset.card_erase_of_mem hbi]
      have : 1 ≤ X.card := Finset.card_pos.2 ⟨bi, hbi⟩
      omega
    · intro σ'' hA2
      refine ⟨X.erase bi, hA2, ?_, (Finset.erase_subset _ _).trans hsub, ?_⟩
      · rw [Finset.card_erase_of_mem hbi]
        have : 1 ≤ X.card := Finset.card_pos.2 ⟨bi, hbi⟩
        omega
      · intro u hu w hw
        have hwX := Finset.mem_of_mem_erase hw
        by_cases hub : u = bi
        · subst hub; exact hmin w hwX
        · have : u ∈ X0 \ X := by
            simp only [Finset.mem_sdiff, Finset.mem_erase] at hu ⊢
            exact ⟨hu.1, fun h => hu.2 ⟨hub, h⟩⟩
          exact hdeg u this w hwX

theorem ad_round {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q) (X1 : Finset (Fin n))
    (i : ℕ) (hi : i < n / 2 - X1.card) (σ : State) (hI : AI S t mem X1 i σ) :
    (v 19 <' v 8).Safe lim σ ∧ (v 19 <' v 8).Holds σ ∧
      Ends lim P d adBody σ (29 * n + 19) (AI S t mem X1 (i + 1)) := by
  obtain ⟨X, hA, hc, hsub, hdeg⟩ := hI
  have hA' := hA
  obtain ⟨hB, hfr, hout, h19⟩ := hA'
  have h8 := hB.2.2.1
  refine ⟨by simp, by simp [h8, h19]; omega, ?_⟩
  have hne : ∃ u, u ∉ X := by
    by_contra h
    have h' : ∀ u, u ∈ X := fun u => by by_contra hu; exact h ⟨u, hu⟩
    have : X = Finset.univ := Finset.eq_univ_iff_forall.2 h'
    have : X.card = n := by rw [this]; simp
    omega
  unfold adBody
  refine Ends.seqB (T₁ := 29 * n + 10) (by omega) ?_
  refine Ends.mono (find_min hok S t σ.mem (X.card : ℤ) 0 (by omega) (fun u => u ∉ X) ?_ ?_ hne
    σ hB h19 rfl) le_rfl ?_
  · intro u; rw [hout u]; unfold bit; split_ifs with h <;> simp [h]
  · intro u; rw [hfr _ (Or.inl (by have := u.isLt; unfold vb; omega))]; exact hst.deg u
  · rintro σ' ⟨gB, g19, gm, bi, g20, hbi, hmin⟩
    have hA1 : AdjM S t mem X σ' := ⟨gB, fun a ha => by rw [gm]; exact hfr a ha,
      fun u => by rw [gm]; exact hout u, g19⟩
    refine Ends.mono (adj_store hok S t mem X σ' hA1 bi g20 1 le_rfl (insert bi X) ?_ .add ?_)
      (by omega) ?_
    · intro u; by_cases hu : u = bi <;> simp [hu]
    · simp [Op.eval, Finset.card_insert_of_notMem hbi]
    · intro σ'' hA2
      refine ⟨insert bi X, hA2, ?_, hsub.trans (Finset.subset_insert _ _), ?_⟩
      · rw [Finset.card_insert_of_notMem hbi]; omega
      · intro u hu w hw
        have hwX : w ∉ X := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hw
          exact hw.2
        have hwb : w ≠ bi := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hw
          exact hw.1
        by_cases hub : u = bi
        · subst hub; exact hmin w hwX
        · have : u ∈ X \ X1 := by
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hu ⊢
            exact ⟨hu.1.resolve_left hub, hu.2⟩
          exact hdeg u this w (by simp [hwX])

theorem F7_round_cost (r n : ℕ) (hr : r ≤ n) :
    r * (3 + 1 + (29 * n + 19)) + (3 + 1) ≤ 29 * (n * n) + 23 * n + 4 := by
  have : r * (29 * n + 23) ≤ n * (29 * n + 23) := Nat.mul_le_mul_right _ hr
  have e : n * (29 * n + 23) = 29 * (n * n) + 23 * n := by ring
  have e2 : r * (3 + 1 + (29 * n + 19)) = r * (29 * n + 23) := by ring_nf
  omega

theorem bis_p4 {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q) (X0 : Finset (Fin n))
    (σ : State) (hI : RI S t mem X0 0 σ) :
    Ends lim P d bisP4 σ (29 * (n * n) + 23 * n + 4) (RI S t mem X0 (X0.card - n / 2)) := by
  have hX0 : X0.card ≤ n := (Finset.card_le_univ X0).trans (by simp)
  unfold bisP4
  refine Ends.whileL (fun i σ => RI S t mem X0 i σ) (X0.card - n / 2) (29 * n + 19) hI
    (by simp only [Cond.cost, Expr.cost]; exact F7_round_cost _ n (by omega)) ?_ ?_
  · intro i σ hi hI; exact rm_round hok S t mem hst X0 i hi σ hI
  · rintro σ' hI'
    refine ⟨by simp, ?_, hI'⟩
    obtain ⟨X, ⟨hB, -, -, h19⟩, hc, -, -⟩ := hI'
    simp [hB.2.2.1, h19]; omega

theorem bis_p5 {lim : Limits} {P : Program} {d K b p q : ℕ} (hok : Ok lim n K b p q d)
    (S : Setup n) (t : ℕ) (mem : ℕ → ℤ) (hst : StructMem mem n K S p q) (X1 : Finset (Fin n))
    (σ : State) (hI : AI S t mem X1 0 σ) :
    Ends lim P d bisP5 σ (29 * (n * n) + 23 * n + 4) (AI S t mem X1 (n / 2 - X1.card)) := by
  unfold bisP5
  refine Ends.whileL (fun i σ => AI S t mem X1 i σ) (n / 2 - X1.card) (29 * n + 19) hI
    (by simp only [Cond.cost, Expr.cost]; exact F7_round_cost _ n (by omega)) ?_ ?_
  · intro i σ hi hI; exact ad_round hok S t mem hst X1 i hi σ hI
  · rintro σ' hI'
    refine ⟨by simp, ?_, hI'⟩
    obtain ⟨X, ⟨hB, -, -, h19⟩, hc, -, -⟩ := hI'
    simp [hB.2.2.1, h19]; omega

end F7

open F7

def bodyBisOut : Stmt :=
  bisP0 ;; bisP1 ;; bisP2 ;; bisP3 ;; bisP4 ;; bisP5 ;; .set 0 (v 11)

namespace F7

theorem F7_adjusted (S : Setup n) (X0 X1 X : Finset (Fin n))
    (h1 : X1.card + (X0.card - n / 2) = X0.card) (h1s : X1 ⊆ X0)
    (h1d : ∀ u ∈ X0 \ X1, ∀ w ∈ X1, S.ρ.graph.degree u ≤ S.ρ.graph.degree w)
    (h2 : X.card = X1.card + (n / 2 - X1.card)) (h2s : X1 ⊆ X)
    (h2d : ∀ u ∈ X \ X1, ∀ w ∈ Finset.univ \ X, S.ρ.graph.degree u ≤ S.ρ.graph.degree w) :
    Adjusted S.ρ.graph X0 X := by
  refine ⟨by omega, fun hle => ?_, fun hle => ?_⟩
  · have hX : X1 = X := Finset.eq_of_subset_of_card_le h2s (by omega)
    subst hX
    refine ⟨h1s, fun u hu w hw => ?_⟩
    convert h1d u hu w hw
  · have hX : X1 = X0 := Finset.eq_of_subset_of_card_le h1s (by omega)
    subst hX
    refine ⟨h2s, fun u hu w hw => ?_⟩
    convert h2d u hu w hw

end F7

open F7

theorem specBisOut (P : Program) (hP : P[iBisOut]? = some bodyBisOut) : SpecBisOut P := by
  refine ⟨bodyBisOut, hP, ?_⟩
  intro lim d n K b p q S mem y t hok hSb hθ hst hval hcard
  have ht : t ≤ n := by rw [← hcard]; exact (Finset.card_le_univ _).trans (by simp)
  have hsq : 1000 * (n + 1) ^ 2 = 1000 * (n * n) + 2000 * n + 1000 := by ring
  unfold bodyBisOut
  refine Ends.seqB (T₁ := 81 * n + 50) (by omega) (Ends.mono (bis_p0 hok S y mem t hst hval)
    le_rfl ?_)
  rintro σ0 ⟨hL0, -, hfr0, -, hout0⟩
  have hrej : ∀ u : Fin n, σ0.mem (vb n 8 + u) = bit (Rejected S u) := by
    intro u; rw [hfr0 _ (Or.inl (by have := u.isLt; unfold vb; omega))]; exact hst.rej u
  refine Ends.seqB (T₁ := 30 * n + 30) (by omega) (Ends.mono (bis_p1 hok S t σ0 hL0 hrej)
    le_rfl ?_)
  intro σ1 hP1
  refine Ends.seqB (T₁ := 20) (by omega) (Ends.mono (bis_p2 hok S t ht σ0.mem σ1 hP1)
    le_rfl ?_)
  rintro σ2 ⟨hB2, hm2⟩
  refine Ends.seqB (T₁ := 42 * n + 10) (by omega) (Ends.mono (bis_p3 hok S y t mem hst σ2 hB2
    (fun a ha => by rw [hm2]; exact hfr0 a ha) (fun u => by rw [hm2]; simpa using hout0 u u.isLt))
    le_rfl ?_)
  rintro σ3 ⟨hB3, h19, hfr3, hout3⟩
  set X0 := chosenSet S y ∪ firstRej S (zStar S t) with hX0
  refine Ends.seqB (T₁ := 29 * (n * n) + 23 * n + 4) (by omega)
    (Ends.mono (bis_p4 hok S t mem hst X0 σ3 ⟨X0, ⟨hB3, hfr3, hout3, h19⟩, by simp, subset_rfl,
      by simp⟩) le_rfl ?_)
  rintro σ4 ⟨X1, hA1, hc1, hs1, hd1⟩
  refine Ends.seqB (T₁ := 29 * (n * n) + 23 * n + 4) (by omega)
    (Ends.mono (bis_p5 hok S t mem hst X1 σ4 ⟨X1, hA1, by simp, subset_rfl, by simp⟩) le_rfl ?_)
  rintro σ5 ⟨X, ⟨hB5, hfr5, hout5, -⟩, hc2, hs2, hd2⟩
  refine Ends.setL (by simp) (by simp; omega) ?_
  refine ⟨by simp [hB5.1.2.2.1], X, fun u => by simpa using hout5 u,
    F7_adjusted S X0 X1 X hc1 hs1 hd1 hc2 hs2 hd2, ?_⟩
  intro a ha
  simp only [List.mem_singleton, forall_eq] at ha
  have := hfr5 a (by omega)
  simpa using this

end IntervalMaxCutEPTAS.Impl
end


