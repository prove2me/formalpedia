-- Prove2me | Definitions.hex_07.hex_aa.Def_IMCEPTAS_Dphelp
-- name    : IMCEPTAS_Dphelp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:44:08.913953+00:00
-- url     : https://prove2.me/theorems/07aac5b1-fa5b-5fad-abfe-e95800a7deb6
-- title:
--   EPTAS for interval Max-Cut: list, local-value and index helpers
-- statement:
--   The helper procedures of the dynamic program and of the reconstruction of Theorem 1.1 (Section 5 of the source), with correctness and cost proofs in the `Light` language.
--
--   1. **Lists**: for a cell $C$, the sorted lists of its own groups $A(C)$ and recent groups $R(C)$, and, for an internal cell, the recent lists of its children and the groups $O(C_j)\setminus O(C)$, in $500(n+b+1)$ steps.
--   2. **Loc**: the local value $\mathrm{Loc}_C(w,w)$ of a vector of counts over the own and recent groups, in $100(|A(C)|+|R(C)|+1)^2$ steps.
--   3. **Horner**: the mixed-radix index of a boundary vector, in $50(\ell+1)$ steps for a list of $\ell$ groups.
--
--   The specifications hold at every call depth (the helpers make no calls). This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_d3.hex_4e.Def_IMCEPTAS_Iface
import Theorems.hex_1b.hex_33.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_3
import Theorems.hex_89.hex_82.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_5
import Theorems.hex_fe.hex_46.Thm_IntervalMaxCutEPTAS_Scheme_lemma_4_9

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

abbrev dh_vA (j : ℕ) (e : Expr) : Expr := .op .add (.op .add (.const 3) (.op .mul (.const (2 + j)) (.var 0))) e

theorem dh_vb_eq (n j : ℕ) : vb n j = 3 + (2 + j) * n := by unfold vb; ring

theorem Ok.dh_word_ge {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 + 4 * lim.space : ℤ) ≤ lim.word := by
  have := h.hword; push_cast at this; exact this

theorem Ok.dh_space_ge {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space := by
  have := h.hspace; unfold tbl0 upB at this; omega

theorem Ok.dh_n_le_word {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (lim.space : ℤ) + 2 ^ 20 * ((n : ℤ) + 1) ^ 4 ≤ lim.word := by
  have h1 := h.dh_word_ge
  have : ((n : ℤ) + 1) ^ 4 ≤ ((n : ℤ) + q + 2) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity); linarith [(Nat.cast_nonneg q : (0:ℤ) ≤ q)]
  have : (0 : ℤ) ≤ lim.space := by positivity
  nlinarith

theorem Ok.dh_word_nonneg {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (lim.space : ℤ) ≤ lim.word ∧ 0 ≤ lim.word ∧ (n : ℤ) + 1 ≤ lim.word := by
  have := h.dh_n_le_word
  have h1 : (0 : ℤ) ≤ lim.space := by positivity
  have h2 : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) ^ 4 := by
    have : (1 : ℤ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0:ℤ) ≤ n)]
    calc (n : ℤ) + 1 = (n + 1) ^ 1 := by ring
      _ ≤ (n + 1) ^ 4 := pow_le_pow_right₀ this (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem Ok.dh_wbig {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (lim.space : ℤ) + 1000 * ((n : ℤ) + 1) ≤ lim.word := by
  have := h.dh_n_le_word
  have h2 : (1 : ℤ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0:ℤ) ≤ n)]
  have h3 : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) ^ 4 := by
    calc (n : ℤ) + 1 = (n + 1) ^ 1 := by ring
      _ ≤ (n + 1) ^ 4 := pow_le_pow_right₀ h2 (by norm_num)
  nlinarith

namespace F4

theorem delta_pos (S : Setup n) (γ : ℝ) (g : Fin n) : 1 ≤ delta S γ g := by
  unfold delta; exact le_max_left _ _

theorem gsize_mem_Dset (S : Setup n) (γ : ℝ) (g : Fin n) : gsize S g ∈ Dset S γ g := by
  unfold Dset; exact Finset.mem_insert_self _ _

theorem Dset_card_pos (S : Setup n) (γ : ℝ) (g : Fin n) : 1 ≤ (Dset S γ g).card :=
  Finset.card_pos.2 ⟨_, gsize_mem_Dset S γ g⟩

theorem ddig_lt_card (S : Setup n) (γ : ℝ) (g : Fin n) (x : ℕ) (hx : x ∈ Dset S γ g) :
    ddig S γ g x < (Dset S γ g).card := by
  unfold ddig
  split_ifs with h
  · have := Dset_card_pos S γ g; omega
  · have hδ := delta_pos S γ g
    have hx' : x ≤ gsize S g := by
      unfold Dset at hx
      rcases Finset.mem_insert.1 hx with h1 | h1
      · omega
      · have := (Finset.mem_filter.1 h1).1; simp at this; omega
    have hsub : ((Finset.range (x / delta S γ g + 1)).image (fun j => j * delta S γ g)) ⊆
        Dset S γ g := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      simp at hj
      unfold Dset
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, Dvd.intro_left j rfl⟩
      have : j * delta S γ g ≤ x / delta S γ g * delta S γ g := Nat.mul_le_mul_right _ (by omega)
      have := Nat.div_mul_le_self x (delta S γ g)
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      simpa [Nat.mul_right_cancel_iff (by omega : 0 < delta S γ g)] using hab)] at hc
    simp at hc; omega

theorem idxOf_lt (S : Setup n) (γ : ℝ) (x : Fin n → ℕ) :
    ∀ L : List (Fin n), (∀ g ∈ L, x g ∈ Dset S γ g) →
      idxOf S γ L x < (L.map (fun g => (Dset S γ g).card)).prod
  | [], _ => by simp [idxOf]
  | g :: gs, h => by
    have h1 := ddig_lt_card S γ g (x g) (h g (by simp))
    have h2 := idxOf_lt S γ x gs (fun g' hg' => h g' (by simp [hg']))
    simp only [idxOf, List.map_cons, List.prod_cons]
    have : (Dset S γ g).card * idxOf S γ gs x + (Dset S γ g).card ≤
        (Dset S γ g).card * (gs.map (fun g => (Dset S γ g).card)).prod := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem prod_pos' (S : Setup n) (γ : ℝ) (M : List (Fin n)) :
    1 ≤ (M.map (fun g => (Dset S γ g).card)).prod := by
  induction M with
  | nil => simp
  | cons g gs ih => simp only [List.map_cons, List.prod_cons]; nlinarith [Dset_card_pos S γ g]

theorem prod_drop_le (S : Setup n) (γ : ℝ) (L : List (Fin n)) (k : ℕ) :
    ((L.drop k).map (fun g => (Dset S γ g).card)).prod ≤
      (L.map (fun g => (Dset S γ g).card)).prod := by
  have hpos := prod_pos' S γ
  conv_rhs => rw [← List.take_append_drop k L, List.map_append, List.prod_append]
  have := hpos (L.take k)
  nlinarith [Nat.zero_le ((L.drop k).map (fun g => (Dset S γ g).card)).prod]

theorem Ends.dh_ldB {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y : ℕ} {s : Stmt} (a : ℕ) (hy : σ.loc y = a) (ha : a < lim.space) (hT : 3 ≤ T)
    (h : Ends lim P d s (σ.setv x (σ.mem a)) (T - 3) Q) :
    Ends lim P d (.seq (.set x (.load (.var y))) s) σ T Q :=
  Ends.setB (by simp [Limits.Addr, hy]; omega) (by simp; omega) (by simpa [hy] using h)

theorem Ends.dh_stB {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {y z : ℕ} {s : Stmt} (a : ℕ) (hy : σ.loc y = a) (ha : a < lim.space) (hT : 3 ≤ T)
    (h : Ends lim P d s (σ.setm a (σ.loc z)) (T - 3) Q) :
    Ends lim P d (.seq (.store (.var y) (.var z)) s) σ T Q :=
  Ends.storeB (by simp) (by simp) (by simp [Limits.Addr, hy]; omega) (by simp; omega)
    (by simpa [hy] using h)

end F4

open F4

def bodyHorner : Stmt :=
  .seq (.set 13 (.op .add (.const 3) (.op .mul (.const 19) (.var 0))))
  (.seq (.set 14 (.op .add (.const 3) (.op .mul (.const 17) (.var 0))))
  (.seq (.set 8 (.const 0))
  (.seq (forL 7 (.const 0) (.var 6)
    (.seq (.set 10 (.op .add (.var 5) (.op .sub (.op .sub (.var 6) (.const 1)) (.var 7))))
    (.seq (.set 9 (.load (.var 10)))
    (.seq (.set 10 (.op .add (.var 13) (.var 9)))
    (.seq (.set 11 (.load (.var 10)))
    (.seq (.set 10 (.op .add (.var 14) (.var 9)))
    (.seq (.set 12 (.load (.var 10)))
      (.set 8 (.op .add (.var 11) (.op .mul (.var 12) (.var 8)))))))))))
  (.set 0 (.var 8)))))

set_option maxHeartbeats 1000000 in
theorem specHornerG (P : Program) (hP : P[iHorner]? = some bodyHorner) : SpecHornerG P := by
  refine ⟨bodyHorner, hP, ?_⟩
  intro lim d d0 n K b p q S mem base L x hok hSb hθ hsm hL hbase hg hprod
  have hsp := hok.dh_space_ge
  obtain ⟨hw1, hw0, hwn⟩ := hok.dh_word_nonneg
  have hwb := hok.dh_wbig
  set γ := gam p q
  set len := L.length with hlen
  have hcard : ∀ g ∈ L, mem (vb n 15 + g) = ((Dset S γ g).card : ℤ) := fun g hgL =>
    hsm.crd g (hg g hgL).1
  have hspz : (lim.space : ℤ) ≥ 3 + 29 * n := by exact_mod_cast (by omega : 3 + 29 * n ≤ lim.space)
  have hlenz : (len : ℤ) ≤ lim.space := by exact_mod_cast (by omega : len ≤ lim.space)
  unfold bodyHorner
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.forB (B := 40) 0 len
    (fun j σ => σ.loc 0 = n ∧ σ.loc 5 = base ∧ σ.loc 6 = len ∧ σ.loc 7 = j ∧
      σ.loc 8 = idxOf S γ (L.drop (len - j)) x ∧ σ.loc 13 = (vb n 17 : ℤ) ∧
      σ.loc 14 = (vb n 15 : ℤ) ∧ σ.mem = mem)
    (by simp [hw0]) (by simp) (Nat.zero_le _) (by push_cast; linarith) ?_ ?_ ?_ ?_ ?_
  · simp [State.setv, frame, stdArgs, hlen, idxOf, vb]
    constructor <;> ring
  · rintro j σ - hj ⟨h0, h5, h6, h7, h8, h13, h14, hm⟩
    exact ⟨h7, by simp, by simp [h6]⟩
  · rintro j σ - hj ⟨h0, h5, h6, h7, h8, h13, h14, hm⟩
    have hi : len - 1 - j < len := by omega
    set g := L[len - 1 - j] with hgdef
    have hgL : g ∈ L := List.getElem_mem _
    have hLg : mem (base + (len - 1 - j)) = (g : ℕ) := hL _ hi
    have hgn := g.isLt
    have hdrop : L.drop (len - (j + 1)) = g :: L.drop (len - j) := by
      rw [hgdef]
      have : len - (j + 1) = len - 1 - j := by omega
      rw [this, List.drop_eq_getElem_cons hi]; congr 2; omega
    have hidx' := idxOf_lt S γ x (L.drop (len - (j + 1)))
      (fun g' hg' => (hg g' (List.mem_of_mem_drop hg')).2.2)
    have hpd := prod_drop_le S γ L (len - (j + 1))
    rw [hdrop] at hidx' hpd
    simp only [idxOf, List.map_cons, List.prod_cons] at hidx' hpd
    have hdig := (hg g hgL).2.1
    have hcr := hcard g hgL
    have hc2 : ((ddig S γ g (x g) + (Dset S γ g).card * idxOf S γ (L.drop (len - j)) x : ℕ) : ℤ)
        ≤ lim.space := by exact_mod_cast (by omega)
    push_cast at hc2
    have hp1 := prod_pos' S γ (L.drop (len - j))
    have hcd : (Dset S γ g).card ≤ (Dset S γ g).card *
        ((L.drop (len - j)).map (fun g => (Dset S γ g).card)).prod := Nat.le_mul_of_pos_right _ hp1
    have hca : ((Dset S γ g).card : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
    have hia : (idxOf S γ (L.drop (len - j)) x : ℤ) ≤ lim.space := by
      have := Dset_card_pos S γ g
      have : idxOf S γ (L.drop (len - j)) x ≤ (Dset S γ g).card * idxOf S γ (L.drop (len - j)) x :=
        Nat.le_mul_of_pos_left _ this
      exact_mod_cast (by omega)
    have hc0 : (0 : ℤ) ≤ ddig S γ g (x g) := by positivity
    have hc1 : (0 : ℤ) ≤ (Dset S γ g).card * idxOf S γ (L.drop (len - j)) x := by positivity
    refine Ends.setB ?_ (by simp) ?_
    · simp [h5, h6, h7, abs_le]
      constructorm* _ ∧ _ <;> omega
    refine Ends.dh_ldB (base + (len - 1 - j)) (by simp; omega) (by omega) (by simp) ?_
    refine Ends.setB (by simp [State.setv, h13, abs_le, hLg, hm, vb]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
    refine Ends.dh_ldB (vb n 17 + g) (by simp [h13, hLg, hm]) (by unfold vb; omega) (by simp) ?_
    refine Ends.setB (by simp [State.setv, h14, abs_le, hLg, hm, vb]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
    refine Ends.dh_ldB (vb n 15 + g) (by simp [h14, hLg, hm]) (by unfold vb; omega) (by simp) ?_
    refine Ends.setL ?_ (by simp) ?_
    · simp [State.setv, h8, hm, hdig, hcr, abs_le]
      constructorm* _ ∧ _ <;> linarith
    · simp [State.setv, h0, h5, h6, h7, h8, h13, h14, hm, hdig, hcr]
      rw [hdrop]; simp only [idxOf]; push_cast; ring
  · simp [forOv]; omega
  · rintro σ ⟨h0, h5, h6, h7, h8, h13, h14, hm⟩
    refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
    simp [h8, hm]

namespace F4

theorem sum_sortL {M : Type} [AddCommMonoid M] (s : Finset (Fin n)) (f : Fin n → M) :
    ∑ g ∈ s, f g = ((s.sort (· ≤ ·)).map f).sum := by
  conv_lhs => rw [← Finset.sort_toFinset s (· ≤ ·)]
  exact List.sum_toFinset f (Finset.sort_nodup s _)

noncomputable def ptm (S : Setup n) (w : Fin n → ℕ) (g g' : Fin n) : ℤ :=
  (w g : ℤ) * ((gsize S g' : ℤ) - w g') + ((gsize S g : ℤ) - w g) * w g'

noncomputable def ownT (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g g' : Fin n) : ℤ :=
  if g < g' ∧ GAdj S g g' then ptm S w g g' else 0

noncomputable def recT (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g g' : Fin n) : ℤ :=
  if GAdj S g g' then ptm S w g g' else 0

noncomputable def selfT (S : Setup n) (w : Fin n → ℕ) (g : Fin n) : ℤ :=
  (w g : ℤ) * ((gsize S g : ℤ) - w g)

noncomputable def Fterm (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g : Fin n) : ℤ :=
  selfT S w g + ((ownList S C).map (ownT S C w g)).sum + ((recList S C).map (recT S C w g)).sum

theorem loc_lists (S : Setup n) (C : ℕ) (w : Fin n → ℕ) :
    Loc S C w w = ((ownList S C).map (Fterm S C w)).sum := by
  unfold Loc
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sum_sortL]
  congr 1
  apply List.map_congr_left
  intro g _
  unfold Fterm selfT ownList recList
  rw [Finset.sum_filter, Finset.sum_filter, sum_sortL, sum_sortL]
  rfl

abbrev dhV (x : ℕ) : Expr := .var x
abbrev dhAdd (a b : Expr) : Expr := .op .add a b
abbrev dhSub (a b : Expr) : Expr := .op .sub a b
abbrev dhMul (a b : Expr) : Expr := .op .mul a b
abbrev dhC (k : ℕ) : Expr := .const k

def innerLoc (lb : ℕ) (c0 : Cond) : Stmt :=
  .seq (.set 27 (dhAdd (dhV lb) (dhV 9))) (.seq (.set 16 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 21) (dhV 16))) (.seq (.set 17 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 22) (dhV 16))) (.seq (.set 18 (.load (dhV 27)))
  (.seq (.set 18 (dhSub (dhV 18) (dhV 17)))
  (.seq (.set 27 (dhAdd (dhV 23) (dhV 16))) (.seq (.set 19 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 24) (dhV 16))) (.seq (.set 20 (.load (dhV 27)))
  (.ite c0 .skip (.ite (.lt (dhV 15) (dhV 14)) .skip (.ite (.lt (dhV 20) (dhV 14)) .skip
    (.ite (.lt (dhV 15) (dhV 19)) .skip (.ite (.lt (dhV 20) (dhV 19)) .skip
      (.set 10 (dhAdd (dhV 10) (dhAdd (dhMul (dhV 12) (dhV 18)) (dhMul (dhV 13) (dhV 17))))))))))))))))))))

def LocCtx (n a r : ℕ) (mem : ℕ → ℤ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 6 = a ∧ σ.loc 7 = r ∧ σ.loc 21 = (vb n 16 : ℤ) ∧ σ.loc 22 = (vb n 13 : ℤ) ∧
    σ.loc 23 = (vb n 9 : ℤ) ∧ σ.loc 24 = (vb n 10 : ℤ) ∧ σ.loc 25 = (vb n 18 : ℤ) ∧
    σ.loc 26 = (vb n 19 : ℤ) ∧ σ.mem = mem

def GCtx (S : Setup n) (w : Fin n → ℕ) (i : ℕ) (g : Fin n) (σ : State) : Prop :=
  σ.loc 8 = i ∧ σ.loc 11 = ((g : ℕ) : ℤ) ∧ σ.loc 12 = w g ∧ σ.loc 13 = (gsize S g : ℤ) - w g ∧
    σ.loc 14 = A S g ∧ σ.loc 15 = B S g

theorem LocCtx.setv {n a r : ℕ} {mem : ℕ → ℤ} {σ : State} (h : LocCtx n a r mem σ) (x : ℕ) (v : ℤ)
    (hx : (8 ≤ x ∧ x ≤ 20) ∨ x = 27) : LocCtx n a r mem (σ.setv x v) := by
  obtain ⟨h0, h6, h7, h21, h22, h23, h24, h25, h26, hm⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm⟩ <;>
    simp only [State.setv_loc, Function.update_apply] <;> split_ifs <;> omega

theorem GCtx.setv {S : Setup n} {w : Fin n → ℕ} {i : ℕ} {g : Fin n} {σ : State}
    (h : GCtx S w i g σ) (x : ℕ) (v : ℤ)
    (hx : x = 9 ∨ x = 10 ∨ (16 ≤ x ∧ x ≤ 20) ∨ x = 27) : GCtx S w i g (σ.setv x v) := by
  obtain ⟨h8, h11, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [State.setv_loc, Function.update_apply] <;> split_ifs <;> omega

theorem gsize_le (S : Setup n) (g : Fin n) : gsize S g ≤ n := by
  unfold gsize; exact (Finset.card_le_univ _).trans (by simp)

theorem cost_lt_vv (x y : ℕ) : (Cond.lt (dhV x) (dhV y)).cost = 3 := rfl
theorem cost_upd : (dhAdd (dhV 10) (dhAdd (dhMul (dhV 12) (dhV 18)) (dhMul (dhV 13) (dhV 17)))).cost = 9 := rfl

set_option maxHeartbeats 1000000 in

theorem iteChain {lim : Limits} {P : Program} {d : ℕ} {S : Setup n} {w : Fin n → ℕ}
    {a r i : ℕ} {mem : ℕ → ℤ} {σ : State} {g g' : Fin n} {acc : ℤ} {j T : ℕ} {c0 : Cond}
    {Pc : Prop}
    (hc : ∀ σ' : State, σ'.loc 11 = ((g : ℕ) : ℤ) → σ'.loc 16 = ((g' : ℕ) : ℤ) →
      c0.Safe lim σ' ∧ (c0.Holds σ' ↔ ¬ Pc))
    (hT : c0.cost + 27 ≤ T)
    (hctx : LocCtx n a r mem σ) (hg : GCtx S w i g σ) (h9 : σ.loc 9 = j) (h10 : σ.loc 10 = acc)
    (h16 : σ.loc 16 = ((g' : ℕ) : ℤ)) (h17 : σ.loc 17 = w g')
    (h18 : σ.loc 18 = (gsize S g' : ℤ) - w g') (h19 : σ.loc 19 = A S g') (h20 : σ.loc 20 = B S g')
    (hwg' : w g' ≤ gsize S g') (hwg : w g ≤ gsize S g)
    (hacc0 : 0 ≤ acc) (hacc : acc + 2 * (n : ℤ) ^ 2 ≤ lim.word) (hn2 : 2 * (n : ℤ) ^ 2 + 1 ≤ lim.word) :
    Ends lim P d (.ite c0 .skip (.ite (.lt (dhV 15) (dhV 14)) .skip (.ite (.lt (dhV 20) (dhV 14)) .skip
      (.ite (.lt (dhV 15) (dhV 19)) .skip (.ite (.lt (dhV 20) (dhV 19)) .skip
      (.set 10 (dhAdd (dhV 10) (dhAdd (dhMul (dhV 12) (dhV 18)) (dhMul (dhV 13) (dhV 17)))))))))) σ T
      (fun σ' => LocCtx n a r mem σ' ∧ GCtx S w i g σ' ∧
      σ'.loc 9 = j ∧ σ'.loc 10 = acc + (if Pc ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧
        A S g' ≤ B S g' then ptm S w g g' else 0)) := by
  have hg0 := hg
  obtain ⟨h8, h11, h12, h13, h14, h15⟩ := hg0
  have hsg := gsize_le S g
  have hsg' := gsize_le S g'
  have hz1 : ((gsize S g' : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg'
  have hz2 : ((w g' : ℕ) : ℤ) ≤ gsize S g' := by exact_mod_cast hwg'
  have hz3 : ((gsize S g : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg
  have hz4 : ((w g : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hwg
  have hz5 : (0 : ℤ) ≤ w g := by positivity
  have hz6 : (0 : ℤ) ≤ w g' := by positivity
  have hskip : ¬ (Pc ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧ A S g' ≤ B S g') →
      Ends lim P d .skip σ 0 (fun σ' => LocCtx n a r mem σ' ∧ GCtx S w i g σ' ∧
      σ'.loc 9 = j ∧ σ'.loc 10 = acc + (if Pc ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧
        A S g' ≤ B S g' then ptm S w g g' else 0)) := fun hn =>
    Ends.skip' ⟨hctx, hg, h9, by rw [if_neg hn, h10]; ring⟩
  obtain ⟨hcs, hch⟩ := hc σ h11 h16
  refine Ends.iteL hcs (by omega) (fun h => Ends.mono (hskip (fun hh => hch.1 h hh.1)) (Nat.zero_le _)
    (fun _ h => h)) (fun h => ?_)
  have hP : Pc := by by_contra hh; exact h (hch.2 hh)
  refine Ends.iteL (by simp) (by simp only [cost_lt_vv]; omega) (fun h' => Ends.mono (hskip (fun hh => ?_))
    (Nat.zero_le _) (fun _ h => h)) (fun h' => ?_)
  · simp [Cond.Holds, h14, h15] at h'; linarith [hh.2.1]
  simp [Cond.Holds, h14, h15] at h'
  refine Ends.iteL (by simp) (by simp only [cost_lt_vv]; omega) (fun h'' => Ends.mono (hskip (fun hh => ?_))
    (Nat.zero_le _) (fun _ h => h)) (fun h'' => ?_)
  · simp [Cond.Holds, h14, h20] at h''; linarith [hh.2.2.1]
  simp [Cond.Holds, h14, h20] at h''
  refine Ends.iteL (by simp) (by simp only [cost_lt_vv]; omega) (fun h3 => Ends.mono (hskip (fun hh => ?_))
    (Nat.zero_le _) (fun _ h => h)) (fun h3 => ?_)
  · simp [Cond.Holds, h15, h19] at h3; linarith [hh.2.2.2.1]
  simp [Cond.Holds, h15, h19] at h3
  refine Ends.iteL (by simp) (by simp only [cost_lt_vv]; omega) (fun h4 => Ends.mono (hskip (fun hh => ?_))
    (Nat.zero_le _) (fun _ h => h)) (fun h4 => ?_)
  · simp [Cond.Holds, h19, h20] at h4; linarith [hh.2.2.2.2]
  simp [Cond.Holds, h19, h20] at h4
  have hm1 : (w g : ℤ) * ((gsize S g' : ℤ) - w g') ≤ (n : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm2 : ((gsize S g : ℤ) - w g) * (w g' : ℤ) ≤ (n : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm3 : 0 ≤ (w g : ℤ) * ((gsize S g' : ℤ) - w g') := mul_nonneg hz5 (by linarith)
  have hm4 : 0 ≤ ((gsize S g : ℤ) - w g) * (w g' : ℤ) := mul_nonneg (by linarith) hz6
  refine Ends.setL ?_ (by simp only [cost_lt_vv, cost_upd]; omega) ?_
  · simp [h10, h12, h13, h17, h18, abs_le]
    rw [abs_of_nonneg (by linarith : (0:ℤ) ≤ ↑(gsize S g') - ↑(w g')),
      abs_of_nonneg (by linarith : (0:ℤ) ≤ ↑(gsize S g) - ↑(w g))]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine ⟨hctx.setv 10 _ (by omega), hg.setv 10 _ (by omega), by simp [h9], ?_⟩
    rw [if_pos ⟨hP, by linarith, by linarith, by linarith, by linarith⟩]
    simp [h10, h12, h13, h17, h18, ptm]

set_option maxHeartbeats 1000000 in
theorem innerLoc_spec {lim : Limits} {P : Program} {d : ℕ} {S : Setup n} {w : Fin n → ℕ}
    {a r i : ℕ} {mem : ℕ → ℤ} {σ : State} {g g' : Fin n} {acc : ℤ} {j base lb : ℕ} {c0 : Cond}
    {Pc : Prop} (hlb : lb = 25 ∨ lb = 26)
    (hc : ∀ σ' : State, σ'.loc 11 = ((g : ℕ) : ℤ) → σ'.loc 16 = ((g' : ℕ) : ℤ) →
      c0.Safe lim σ' ∧ (c0.Holds σ' ↔ ¬ Pc))
    (hc0 : c0.cost ≤ 5)
    (hctx : LocCtx n a r mem σ) (hg : GCtx S w i g σ) (h9 : σ.loc 9 = j) (h10 : σ.loc 10 = acc)
    (hlb' : σ.loc lb = base) (hba : base + j < lim.space) (hmb : mem (base + j) = (g' : ℕ))
    (hw' : mem (vb n 16 + g') = w g') (hwg' : w g' ≤ gsize S g')
    (hs' : mem (vb n 13 + g') = gsize S g') (hwg : w g ≤ gsize S g)
    (hsp : 3 + 29 * n ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hacc0 : 0 ≤ acc) (hacc : acc + 2 * (n : ℤ) ^ 2 ≤ lim.word) (hn2 : 2 * (n : ℤ) ^ 2 + 1 ≤ lim.word)
    (hmA : mem (vb n 9 + g') = A S g') (hmB : mem (vb n 10 + g') = B S g') :
    Ends lim P d (innerLoc lb c0) σ 75 (fun σ' => LocCtx n a r mem σ' ∧ GCtx S w i g σ' ∧
      σ'.loc 9 = j ∧ σ'.loc 10 = acc + (if Pc ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧
        A S g' ≤ B S g' then ptm S w g g' else 0)) := by
  obtain ⟨h0, h6, h7, h21, h22, h23, h24, h25, h26, hm⟩ := hctx
  obtain ⟨h8, h11, h12, h13, h14, h15⟩ := hg
  have hgn := g.isLt
  have hgn' := g'.isLt
  have hsg := gsize_le S g
  have hsg' := gsize_le S g'
  have hbz : (base : ℤ) + j ≤ lim.space := by exact_mod_cast hba.le
  have hnw0 : (3 + 29 * n : ℤ) ≤ lim.word := by
    have : ((3 + 29 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    push_cast at this; omega
  have hlb6 : lb ≠ 27 ∧ lb ≠ 16 ∧ lb ≠ 9 := by omega
  unfold innerLoc
  refine Ends.setB (by simp [h9, hlb', abs_le]; constructor <;> omega) (by simp) ?_
  refine Ends.dh_ldB (base + j) (by simp [h9, hlb']) hba (by simp) ?_
  refine Ends.setB (by simp [State.setv, h21, hm, hmb, abs_le, vb]; constructor <;> omega)
    (by simp) ?_
  refine Ends.dh_ldB (vb n 16 + g') (by simp [State.setv, h21, hm, hmb]) (by unfold vb; omega)
    (by simp) ?_
  refine Ends.setB (by simp [State.setv, h22, hm, hmb, abs_le, vb]; constructor <;> omega)
    (by simp) ?_
  refine Ends.dh_ldB (vb n 13 + g') (by simp [State.setv, h22, hm, hmb]) (by unfold vb; omega)
    (by simp) ?_
  have hz1 : ((gsize S g' : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg'
  have hz2 : ((w g' : ℕ) : ℤ) ≤ gsize S g' := by exact_mod_cast hwg'
  have hz3 : ((gsize S g : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg
  have hz4 : ((w g : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hwg
  have hz5 : (0 : ℤ) ≤ w g := by positivity
  have hz6 : (0 : ℤ) ≤ w g' := by positivity
  have hnw : (3 + 29 * n : ℤ) ≤ lim.word := by
    have : ((3 + 29 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    push_cast at this; omega
  refine Ends.setB (by simp [State.setv, hm, hs', hw', abs_le]; constructor <;> omega)
    (by simp) ?_
  refine Ends.setB (by simp [State.setv, h23, hm, hmb, abs_le, vb]; constructor <;> omega)
    (by simp) ?_
  refine Ends.dh_ldB (vb n 9 + g') (by simp [State.setv, h23, hm, hmb]) (by unfold vb; omega)
    (by simp) ?_
  refine Ends.setB (by simp [State.setv, h24, hm, hmb, abs_le, vb]; constructor <;> omega)
    (by simp) ?_
  refine Ends.dh_ldB (vb n 10 + g') (by simp [State.setv, h24, hm, hmb]) (by unfold vb; omega)
    (by simp) ?_
  refine iteChain hc (by simp only [dhAdd, dhSub, dhV, Expr.cost]; omega) (by simp [LocCtx, h0, h6, h7, h21, h22, h23, h24, h25, h26, hm])
    (by simp [GCtx, h8, h11, h12, h13, h14, h15]) (by simp [h9]) (by simp [h10]) (by simp [hm, hmb])
    (by simp [hm, hw']) (by simp [hm, hw', hs']) (by simp [hm, hmA]) (by simp [hm, hmB])
    hwg' hwg hacc0 hacc hn2

theorem list_sum_bd {α : Type} (l : List α) (f : α → ℤ) (M : ℤ)
    (h : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ M) : 0 ≤ (l.map f).sum ∧ (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    obtain ⟨i1, i2⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast
    constructor <;> nlinarith

theorem ptm_bd (S : Setup n) (w : Fin n → ℕ) (g g' : Fin n) (hw : w g ≤ gsize S g)
    (hw' : w g' ≤ gsize S g') : 0 ≤ ptm S w g g' ∧ ptm S w g g' ≤ 2 * (n : ℤ) ^ 2 := by
  have hsg := gsize_le S g
  have hsg' := gsize_le S g'
  have hz1 : ((gsize S g' : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg'
  have hz2 : ((w g' : ℕ) : ℤ) ≤ gsize S g' := by exact_mod_cast hw'
  have hz3 : ((gsize S g : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg
  have hz4 : ((w g : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hw
  have hz5 : (0 : ℤ) ≤ w g := by positivity
  have hz6 : (0 : ℤ) ≤ w g' := by positivity
  have hm1 : (w g : ℤ) * ((gsize S g' : ℤ) - w g') ≤ (n : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm2 : ((gsize S g : ℤ) - w g) * (w g' : ℤ) ≤ (n : ℤ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm3 : 0 ≤ (w g : ℤ) * ((gsize S g' : ℤ) - w g') := mul_nonneg hz5 (by linarith)
  have hm4 : 0 ≤ ((gsize S g : ℤ) - w g) * (w g' : ℤ) := mul_nonneg (by linarith) hz6
  unfold ptm; constructor <;> linarith

theorem selfT_bd (S : Setup n) (w : Fin n → ℕ) (g : Fin n) (hw : w g ≤ gsize S g) :
    0 ≤ selfT S w g ∧ selfT S w g ≤ (n : ℤ) ^ 2 := by
  have hsg := gsize_le S g
  have hz3 : ((gsize S g : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg
  have hz4 : ((w g : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hw
  have hz5 : (0 : ℤ) ≤ w g := by positivity
  unfold selfT
  exact ⟨mul_nonneg hz5 (by linarith), by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem own_card_le (S : Setup n) (C : ℕ) : (ownList S C).length ≤ n := by
  unfold ownList; rw [Finset.length_sort]; exact (Finset.card_le_univ _).trans (by simp)

theorem rec_card_le (S : Setup n) (C : ℕ) : (recList S C).length ≤ n := by
  unfold recList; rw [Finset.length_sort]; exact (Finset.card_le_univ _).trans (by simp)

def Bd (n : ℕ) : ℤ := (n : ℤ) ^ 2 * (1 + 4 * n)

theorem Bd_nonneg (n : ℕ) : 0 ≤ Bd n := by unfold Bd; positivity

theorem inner_bd (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g : Fin n)
    (hW : ∀ g ∈ own S C ∪ recent S C, w g ≤ gsize S g) (hg : g ∈ own S C) (j j' : ℕ) :
    0 ≤ selfT S w g + (((ownList S C).take j).map (ownT S C w g)).sum +
      (((recList S C).take j').map (recT S C w g)).sum ∧
    selfT S w g + (((ownList S C).take j).map (ownT S C w g)).sum +
      (((recList S C).take j').map (recT S C w g)).sum ≤ Bd n := by
  have hwg := hW g (Finset.mem_union_left _ hg)
  have h1 := selfT_bd S w g hwg
  have h2 := list_sum_bd ((ownList S C).take j) (ownT S C w g) (2 * (n : ℤ) ^ 2) (fun x hx => by
    have hx' : x ∈ own S C := by
      have := List.mem_of_mem_take hx; unfold ownList at this; simpa using this
    have := ptm_bd S w g x hwg (hW x (Finset.mem_union_left _ hx'))
    unfold ownT; split_ifs <;> constructor <;> linarith)
  have h3 := list_sum_bd ((recList S C).take j') (recT S C w g) (2 * (n : ℤ) ^ 2) (fun x hx => by
    have hx' : x ∈ recent S C := by
      have := List.mem_of_mem_take hx; unfold recList at this; simpa using this
    have := ptm_bd S w g x hwg (hW x (Finset.mem_union_right _ hx'))
    unfold recT; split_ifs <;> constructor <;> linarith)
  have l1 : (((ownList S C).take j).length : ℤ) ≤ n := by
    have := own_card_le S C; rw [List.length_take]; exact_mod_cast (by omega)
  have l2 : (((recList S C).take j').length : ℤ) ≤ n := by
    have := rec_card_le S C; rw [List.length_take]; exact_mod_cast (by omega)
  have hn2 : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
  have e1 : (((ownList S C).take j).length : ℤ) * (2 * (n : ℤ) ^ 2) ≤ n * (2 * (n : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right l1 (by positivity)
  have e2 : (((recList S C).take j').length : ℤ) * (2 * (n : ℤ) ^ 2) ≤ n * (2 * (n : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right l2 (by positivity)
  unfold Bd
  constructor <;> nlinarith

theorem Fterm_eq (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g : Fin n) :
    Fterm S C w g = selfT S w g + (((ownList S C).take (ownList S C).length).map (ownT S C w g)).sum +
      (((recList S C).take (recList S C).length).map (recT S C w g)).sum := by
  simp [Fterm]

theorem Fterm_bd (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g : Fin n)
    (hW : ∀ g ∈ own S C ∪ recent S C, w g ≤ gsize S g) (hg : g ∈ own S C) :
    0 ≤ Fterm S C w g ∧ Fterm S C w g ≤ Bd n := by
  rw [Fterm_eq]; exact inner_bd S C w g hW hg _ _

theorem prefix_bd (S : Setup n) (C : ℕ) (w : Fin n → ℕ)
    (hW : ∀ g ∈ own S C ∪ recent S C, w g ≤ gsize S g) (i : ℕ) :
    0 ≤ (((ownList S C).take i).map (Fterm S C w)).sum ∧
      (((ownList S C).take i).map (Fterm S C w)).sum ≤ (min i (ownList S C).length : ℕ) * Bd n := by
  have := list_sum_bd ((ownList S C).take i) (Fterm S C w) (Bd n) (fun x hx => by
    have hx' : x ∈ own S C := by
      have := List.mem_of_mem_take hx; unfold ownList at this; simpa using this
    exact Fterm_bd S C w x hW hx')
  simpa [List.length_take] using this

theorem gadj_iff (S : Setup n) (g g' : Fin n) :
    GAdj S g g' ↔ g ≠ g' ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧ A S g' ≤ B S g' := by
  unfold GAdj; simp only [max_le_iff, le_min_iff]; tauto

theorem ownT_eq (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g g' : Fin n)
    [Decidable (g < g' ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧ A S g' ≤ B S g')] :
    (if g < g' ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧ A S g' ≤ B S g' then
      ptm S w g g' else 0) = ownT S C w g g' := by
  unfold ownT
  refine if_congr ?_ rfl rfl
  rw [gadj_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, ne_of_lt h1, h2⟩
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

theorem recT_eq (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (g g' : Fin n)
    [Decidable (g ≠ g' ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧ A S g' ≤ B S g')] :
    (if g ≠ g' ∧ A S g ≤ B S g ∧ A S g ≤ B S g' ∧ A S g' ≤ B S g ∧ A S g' ≤ B S g' then
      ptm S w g g' else 0) = recT S C w g g' := by
  unfold recT; exact if_congr (gadj_iff S g g').symm rfl rfl

theorem wordBd {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) :
    (n : ℤ) * Bd n + 2 * (n : ℤ) ^ 2 + 1 ≤ lim.word := by
  have h1 := h.dh_n_le_word
  have h0 : (0 : ℤ) ≤ lim.space := by positivity
  have hn : (0 : ℤ) ≤ n := by positivity
  have : (n : ℤ) * Bd n + 2 * (n : ℤ) ^ 2 + 1 ≤ 2 ^ 20 * ((n : ℤ) + 1) ^ 4 := by
    unfold Bd; nlinarith [pow_nonneg hn 3, pow_nonneg hn 4, sq_nonneg (n : ℤ)]
  linarith

theorem sum_take_succ {α : Type} (l : List α) (f : α → ℤ) (j : ℕ) (hj : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
  rw [List.take_succ, List.getElem?_eq_getElem hj, List.map_append, List.sum_append]; simp

theorem notRej_of_own {S : Setup n} {C : ℕ} {g : Fin n} (h : g ∈ own S C) : ¬ Rejected S g := by
  unfold own groups at h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.1

theorem notRej_of_rec {S : Setup n} {C : ℕ} {g : Fin n} (h : g ∈ recent S C) : ¬ Rejected S g := by
  unfold recent groups at h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1.1

theorem mem_ownList {S : Setup n} {C : ℕ} {g : Fin n} : g ∈ ownList S C ↔ g ∈ own S C := by
  unfold ownList; simp

theorem mem_recList {S : Setup n} {C : ℕ} {g : Fin n} : g ∈ recList S C ↔ g ∈ recent S C := by
  unfold recList; simp

theorem c0own_ok {lim : Limits} (g g' : Fin n) (hw : (n : ℤ) + 1 ≤ lim.word) :
    ∀ σ' : State, σ'.loc 11 = ((g : ℕ) : ℤ) → σ'.loc 16 = ((g' : ℕ) : ℤ) →
      (Cond.lt (dhV 16) (dhAdd (dhV 11) (dhC 1))).Safe lim σ' ∧
      ((Cond.lt (dhV 16) (dhAdd (dhV 11) (dhC 1))).Holds σ' ↔ ¬ g < g') := by
  intro σ' h11 h16
  have := g.isLt
  have hgz : ((g : ℕ) : ℤ) < n := by exact_mod_cast this
  refine ⟨?_, ?_⟩
  · simp [Cond.Safe, h11, abs_le]; omega
  · constructor
    · intro h hlt; have : (g : ℕ) < g' := hlt; simp [Cond.Holds, h11, h16] at h; omega
    · intro h; have : ¬ (g : ℕ) < g' := h; simp [Cond.Holds, h11, h16]; omega

theorem c0rec_ok {lim : Limits} (g g' : Fin n) :
    ∀ σ' : State, σ'.loc 11 = ((g : ℕ) : ℤ) → σ'.loc 16 = ((g' : ℕ) : ℤ) →
      (Cond.eq (dhV 11) (dhV 16)).Safe lim σ' ∧ ((Cond.eq (dhV 11) (dhV 16)).Holds σ' ↔ ¬ g ≠ g') := by
  intro σ' h11 h16
  refine ⟨by simp [Cond.Safe], ?_⟩
  simp only [Cond.Holds, Expr.val, h11, h16]
  constructor
  · intro h; exact not_not.2 (Fin.ext (by exact_mod_cast h))
  · intro h; rw [not_not.1 h]

def outerLoc : Stmt :=
  .seq (.set 27 (dhAdd (dhV 25) (dhV 8))) (.seq (.set 11 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 21) (dhV 11))) (.seq (.set 12 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 22) (dhV 11))) (.seq (.set 13 (.load (dhV 27)))
  (.seq (.set 13 (dhSub (dhV 13) (dhV 12)))
  (.seq (.set 27 (dhAdd (dhV 23) (dhV 11))) (.seq (.set 14 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 24) (dhV 11))) (.seq (.set 15 (.load (dhV 27)))
  (.seq (.set 10 (dhAdd (dhV 10) (dhMul (dhV 12) (dhV 13))))
  (.seq (forL 9 (dhC 0) (dhV 6) (innerLoc 25 (.lt (dhV 16) (dhAdd (dhV 11) (dhC 1)))))
    (forL 9 (dhC 0) (dhV 7) (innerLoc 26 (.eq (dhV 11) (dhV 16))))))))))))))))

def OI (S : Setup n) (C : ℕ) (w : Fin n → ℕ) (mem : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  LocCtx n (ownList S C).length (recList S C).length mem σ ∧ σ.loc 8 = i ∧
    σ.loc 10 = (((ownList S C).take i).map (Fterm S C w)).sum

set_option maxHeartbeats 1000000 in
theorem outerLoc_spec {lim : Limits} {P : Program} {d K p q : ℕ} {S : Setup n} {w : Fin n → ℕ}
    {C : ℕ} {mem : ℕ → ℤ} {σ : State} {i : ℕ}
    (hsm : StructMem mem n K S p q)
    (hO : ArrL mem (vb n 18) (ownList S C)) (hR : ArrL mem (vb n 19) (recList S C))
    (hW : ∀ g ∈ own S C ∪ recent S C, mem (vb n 16 + g) = w g ∧ w g ≤ gsize S g)
    (hsp : 3 + 29 * n ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hwd : (n : ℤ) * Bd n + 2 * (n : ℤ) ^ 2 + 1 ≤ lim.word)
    (hI : OI S C w mem i σ) (hi : i < (ownList S C).length) :
    Ends lim P d outerLoc σ (57 + 83 * ((ownList S C).length + (recList S C).length))
      (fun σ' => σ'.loc 8 = i ∧ OI S C w mem (i + 1) (σ'.setv 8 (i + 1))) := by
  obtain ⟨hctx, h8, h10⟩ := hI
  have hctx0 := hctx
  obtain ⟨h0, h6, h7, h21, h22, h23, h24, h25, h26, hm⟩ := hctx0
  have haN := own_card_le S C
  have hrN := rec_card_le S C
  have hW' : ∀ g ∈ own S C ∪ recent S C, w g ≤ gsize S g := fun g hg => (hW g hg).2
  set g := (ownList S C)[i] with hgdef
  have hgO : mem (vb n 18 + i) = (g : ℕ) := hO i hi
  have hgown : g ∈ own S C := mem_ownList.1 (List.getElem_mem _)
  have hgW := hW g (Finset.mem_union_left _ hgown)
  have hsz : mem (vb n 13 + g) = gsize S g := hsm.gsz g (notRej_of_own hgown)
  have hAg : mem (vb n 9 + g) = A S g := hsm.aa g
  have hBg : mem (vb n 10 + g) = B S g := hsm.bb g
  have hgn := g.isLt
  have hPb := prefix_bd S C w hW' i
  have hBd := Bd_nonneg n
  have hPi1 : (((ownList S C).take i).map (Fterm S C w)).sum + Bd n ≤ (n : ℤ) * Bd n := by
    have e : ((min i (ownList S C).length : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast (by omega)
    nlinarith
  have hnw0 : (3 + 29 * n : ℤ) ≤ lim.word := by
    have : ((3 + 29 * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    push_cast at this; omega
  have hsT := selfT_bd S w g hgW.2
  have hsg := gsize_le S g
  have hz3 : ((gsize S g : ℕ) : ℤ) ≤ n := by exact_mod_cast hsg
  have hz4 : ((w g : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hgW.2
  have hz5 : (0 : ℤ) ≤ w g := by positivity
  have hv : ((vb n 16 : ℕ) : ℤ) = 3 + 18 * n ∧ ((vb n 13 : ℕ) : ℤ) = 3 + 15 * n ∧
      ((vb n 9 : ℕ) : ℤ) = 3 + 11 * n ∧ ((vb n 10 : ℕ) : ℤ) = 3 + 12 * n ∧
      ((vb n 18 : ℕ) : ℤ) = 3 + 20 * n ∧ ((vb n 19 : ℕ) : ℤ) = 3 + 21 * n := by
    unfold vb; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨hv16, hv13, hv9, hv10, hv18, hv19⟩ := hv
  have hiz : (i : ℤ) < n := by exact_mod_cast (by omega : i < n)
  have hgz : ((g : ℕ) : ℤ) < n := by exact_mod_cast hgn
  unfold outerLoc
  refine Ends.setB (by simp [h8, h25, abs_le]; constructor <;> omega) (by simp <;> omega) ?_
  refine Ends.dh_ldB (vb n 18 + i) (by simp [h8, h25, vb]) (by unfold vb; omega) (by simp <;> omega) ?_
  refine Ends.setB (by simp [State.setv, h21, hm, hgO, abs_le]; constructor <;> omega)
    (by simp <;> omega) ?_
  refine Ends.dh_ldB (vb n 16 + g) (by simp [State.setv, h21, hm, hgO]) (by unfold vb; omega)
    (by simp <;> omega) ?_
  refine Ends.setB (by simp [State.setv, h22, hm, hgO, abs_le]; constructor <;> omega)
    (by simp <;> omega) ?_
  refine Ends.dh_ldB (vb n 13 + g) (by simp [State.setv, h22, hm, hgO]) (by unfold vb; omega)
    (by simp <;> omega) ?_
  refine Ends.setB (by simp [State.setv, hm, hsz, hgW.1, abs_le]; constructor <;> omega)
    (by simp <;> omega) ?_
  refine Ends.setB (by simp [State.setv, h23, hm, hgO, abs_le]; constructor <;> omega)
    (by simp <;> omega) ?_
  refine Ends.dh_ldB (vb n 9 + g) (by simp [State.setv, h23, hm, hgO]) (by unfold vb; omega)
    (by simp <;> omega) ?_
  refine Ends.setB (by simp [State.setv, h24, hm, hgO, abs_le]; constructor <;> omega)
    (by simp <;> omega) ?_
  refine Ends.dh_ldB (vb n 10 + g) (by simp [State.setv, h24, hm, hgO]) (by unfold vb; omega)
    (by simp <;> omega) ?_
  refine Ends.setB ?_ (by simp <;> omega) ?_
  · have : (w g : ℤ) * ((gsize S g : ℤ) - w g) = selfT S w g := rfl
    simp [State.setv, h10, hm, hsz, hgW.1, abs_le]
    rw [abs_of_nonneg (by linarith : (0:ℤ) ≤ ↑(gsize S g) - ↑(w g)), this, ← List.map_take]
    refine ⟨by linarith, by linarith, by linarith⟩
  have haz : ((ownList S C).length : ℤ) ≤ n := by exact_mod_cast haN
  have hrz : ((recList S C).length : ℤ) ≤ n := by exact_mod_cast hrN
  have hn1 : (n : ℤ) + 1 ≤ lim.word := by omega
  have hn2 : 2 * (n : ℤ) ^ 2 + 1 ≤ lim.word := by nlinarith
  refine Ends.forB (x := 9) 0 (ownList S C).length 75
    (fun J σ' => LocCtx n (ownList S C).length (recList S C).length mem σ' ∧ GCtx S w i g σ' ∧
      σ'.loc 9 = J ∧ σ'.loc 10 = (((ownList S C).take i).map (Fterm S C w)).sum + selfT S w g +
        (((ownList S C).take J).map (ownT S C w g)).sum)
    (by simp; omega) (by simp) (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, by simp, ?_⟩
    · simp [LocCtx, h0, h6, h7, h21, h22, h23, h24, h25, h26, hm]
    · simp [GCtx, h8, hm, hgO, hsz, hgW.1, hAg, hBg]
    · simp [h10, hm, hsz, hgW.1, selfT]
  · rintro J σ' - hJ ⟨hc, -, h9, -⟩
    exact ⟨h9, by simp, by simp [hc.2.1]⟩
  · rintro J σ' - hJ ⟨hc, hg, h9, h10'⟩
    have hbd := inner_bd S C w g hW' hgown J 0
    simp only [List.take_zero, List.map_nil, List.sum_nil, add_zero] at hbd
    set g' := (ownList S C)[J] with hg'def
    have hmb : mem (vb n 18 + J) = (g' : ℕ) := hO J hJ
    have hg'own : g' ∈ own S C := mem_ownList.1 (List.getElem_mem _)
    have hg'W := hW g' (Finset.mem_union_left _ hg'own)
    refine Ends.mono (innerLoc_spec (lb := 25) (base := vb n 18) (Or.inl rfl) (c0own_ok g g' hn1)
      (le_of_eq rfl) hc hg h9 h10' hc.2.2.2.2.2.2.2.1 (by unfold vb; omega) hmb hg'W.1 hg'W.2
      (hsm.gsz g' (notRej_of_own hg'own)) hgW.2 hsp hspw (by linarith) (by linarith) hn2
      (hsm.aa g') (hsm.bb g')) le_rfl ?_
    rintro σ'' ⟨hc'', hg'', h9'', h10''⟩
    refine ⟨h9'', hc''.setv 9 _ (by omega), hg''.setv 9 _ (by omega), by simp, ?_⟩
    simp only [State.setv_loc, Function.update_apply, if_neg (by norm_num : (10 : ℕ) ≠ 9), h10'']
    rw [ownT_eq, sum_take_succ _ _ _ hJ]; ring
  · simp [forOv]; omega
  · rintro σ' ⟨hc, hg, h9, h10'⟩
    refine Ends.forL' 0 (recList S C).length 75
      (fun J σ' => LocCtx n (ownList S C).length (recList S C).length mem σ' ∧ GCtx S w i g σ' ∧
        σ'.loc 9 = J ∧ σ'.loc 10 = (((ownList S C).take i).map (Fterm S C w)).sum + selfT S w g +
          (((ownList S C).take (ownList S C).length).map (ownT S C w g)).sum +
          (((recList S C).take J).map (recT S C w g)).sum)
      (by simp; omega) (by simp) (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
    · refine ⟨hc.setv 9 _ (by omega), hg.setv 9 _ (by omega), by simp, ?_⟩
      simp [h10']
    · rintro J σ' - hJ ⟨hc, -, h9, -⟩
      exact ⟨h9, by simp, by simp [hc.2.2.1]⟩
    · rintro J σ' - hJ ⟨hc, hg, h9, h10'⟩
      have hbd := inner_bd S C w g hW' hgown (ownList S C).length J
      set g' := (recList S C)[J] with hg'def
      have hmb : mem (vb n 19 + J) = (g' : ℕ) := hR J hJ
      have hg'rec : g' ∈ recent S C := mem_recList.1 (List.getElem_mem _)
      have hg'W := hW g' (Finset.mem_union_right _ hg'rec)
      refine Ends.mono (innerLoc_spec (lb := 26) (base := vb n 19) (Or.inr rfl) (c0rec_ok g g')
        (by decide) hc hg h9 h10' hc.2.2.2.2.2.2.2.2.1 (by unfold vb; omega) hmb hg'W.1 hg'W.2
        (hsm.gsz g' (notRej_of_rec hg'rec)) hgW.2 hsp hspw (by linarith) (by linarith) hn2
        (hsm.aa g') (hsm.bb g')) le_rfl ?_
      rintro σ'' ⟨hc'', hg'', h9'', h10''⟩
      refine ⟨h9'', hc''.setv 9 _ (by omega), hg''.setv 9 _ (by omega), by simp, ?_⟩
      simp only [State.setv_loc, Function.update_apply, if_neg (by norm_num : (10 : ℕ) ≠ 9), h10'']
      rw [recT_eq, sum_take_succ _ _ _ hJ]; ring
    · simp [forOv]; omega
    · rintro σ'' ⟨hc'', hg'', h9'', h10''⟩
      refine ⟨hg''.1, hc''.setv 8 _ (by omega), by simp, ?_⟩
      simp only [State.setv_loc, Function.update_apply, if_neg (by norm_num : (10 : ℕ) ≠ 8), h10'']
      rw [sum_take_succ _ _ _ hi, Fterm_eq]; ring

end F4

def bodyLoc : Stmt :=
  .seq (.set 21 (dhAdd (dhC 3) (dhMul (dhC 18) (dhV 0))))
  (.seq (.set 22 (dhAdd (dhC 3) (dhMul (dhC 15) (dhV 0))))
  (.seq (.set 23 (dhAdd (dhC 3) (dhMul (dhC 11) (dhV 0))))
  (.seq (.set 24 (dhAdd (dhC 3) (dhMul (dhC 12) (dhV 0))))
  (.seq (.set 25 (dhAdd (dhC 3) (dhMul (dhC 20) (dhV 0))))
  (.seq (.set 26 (dhAdd (dhC 3) (dhMul (dhC 21) (dhV 0))))
  (.seq (.set 27 (dhAdd (dhAdd (dhAdd (dhC 5) (dhMul (dhC 29) (dhV 0))) (dhMul (dhC 8) (dhV 1)))
    (dhMul (dhC 2) (dhV 2))))
  (.seq (.set 6 (.load (dhV 27)))
  (.seq (.set 27 (dhAdd (dhV 27) (dhC 1)))
  (.seq (.set 7 (.load (dhV 27)))
  (.seq (.set 10 (dhC 0))
  (.seq (forL 8 (dhC 0) (dhV 6) outerLoc)
    (.set 0 (dhV 10)))))))))))))

set_option maxHeartbeats 1000000 in
theorem specLocG (P : Program) (hP : P[iLoc]? = some bodyLoc) : SpecLocG P := by
  refine ⟨bodyLoc, hP, ?_⟩
  intro lim d d0 n K b p q S mem C w hok hSb hθ hsm hC1 hCK hO hR hla hlr hW
  have hsp := hok.dh_space_ge
  have hsp' : 3 + 29 * n ≤ lim.space := by omega
  obtain ⟨hw1, hw0, hwn⟩ := hok.dh_word_nonneg
  have hwd := wordBd hok
  have hwb := hok.dh_wbig
  have hspz : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hlo : (ownList S C).length = (own S C).card := by unfold ownList; simp
  have hlr' : (recList S C).length = (recent S C).card := by unfold recList; simp
  have haN := own_card_le S C
  have hrN := rec_card_le S C
  have haz : ((ownList S C).length : ℤ) ≤ n := by exact_mod_cast haN
  have hBd := Bd_nonneg n
  have hlens : lensB n K b = 5 + 29 * n + 8 * K + 2 * b := by unfold lensB upB; omega
  unfold bodyLoc
  refine Ends.mono (T := 62 + ((dhC 0).cost + 1 + (((ownList S C).length - 0) *
    (forOv (dhV 6) + (57 + 83 * ((ownList S C).length + (recList S C).length))) +
    ((dhV 6).cost + 3))) + 2) ?_ ?_ (fun _ h => h)
  rotate_left
  · simp only [Expr.cost, forOv, dhV, dhC, Nat.sub_zero]
    have e1 : (ownList S C).length * (8 + (57 + 83 * ((ownList S C).length + (recList S C).length))) ≤
        ((ownList S C).length + (recList S C).length) *
          (65 + 83 * ((ownList S C).length + (recList S C).length)) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [← hlo, ← hlr']
    nlinarith
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructorm* _ ∧ _ <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.dh_ldB (lensB n K b) (by simp [frame, stdArgs, hlens]) (by omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le]; constructor <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.dh_ldB (lensB n K b + 1) (by simp [frame, stdArgs, hlens]) (by omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.setB (by simp; omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
  refine Ends.forB (x := 8) 0 (ownList S C).length (57 + 83 * ((ownList S C).length +
      (recList S C).length)) (OI S C w mem) (by simp; omega) (by simp) (Nat.zero_le _)
      (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, by simp, by simp⟩
    simp [LocCtx, frame, stdArgs, hla, hlr, hlo, hlr', vb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rintro j σ - hj ⟨hc, h8, -⟩
    exact ⟨h8, by simp, by simp [hc.2.1]⟩
  · intro j σ _ hj hI
    exact outerLoc_spec hsm hO hR hW hsp' (by omega) hwd hI hj
  · simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega
  · rintro σ ⟨hc, h8, h10⟩
    refine Ends.setL (by simp) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV]; omega) ?_
    refine ⟨?_, by simp [hc.2.2.2.2.2.2.2.2.2]⟩
    simp only [State.setv_loc, Function.update_apply, if_pos rfl, Expr.val, h10]
    rw [loc_lists, List.take_length, if_pos trivial]

theorem specHorner (P : Program) (hP : P[iHorner]? = some bodyHorner) : SpecHorner P :=
  (specHornerG P hP).spec

theorem specLoc (P : Program) (hP : P[iLoc]? = some bodyLoc) : SpecLoc P :=
  (specLocG P hP).spec

end IntervalMaxCutEPTAS.Impl

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

namespace F4

theorem log_div_pow' (C k : ℕ) : Nat.log 2 (C / 2 ^ k) = Nat.log 2 C - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.log_div_base, ih]; omega

theorem log_add_of_div {C k α : ℕ} (hα : 1 ≤ α) (h : C / 2 ^ k = α) :
    Nat.log 2 α + k = Nat.log 2 C := by
  have h1 : 2 ^ k ≤ C := by
    by_contra hc; push Not at hc; rw [Nat.div_eq_of_lt hc] at h; omega
  have h2 : k ≤ Nat.log 2 C := Nat.le_log_of_pow_le (by norm_num) h1
  rw [← h, log_div_pow']; omega

theorem child_div (C k : ℕ) (j : ℕ) (hj : j < 2) : (2 * C + j) / 2 ^ (k + 1) = C / 2 ^ k := by
  rw [pow_succ, mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
  congr 1; omega

theorem log_child (C j : ℕ) (hC : 1 ≤ C) (hj : j < 2) :
    Nat.log 2 (2 * C + j) = Nat.log 2 C + 1 := by
  have h1 := log_div_pow' (2 * C + j) 1
  rw [pow_one, show (2 * C + j) / 2 = C by omega] at h1
  have h2 : 1 ≤ Nat.log 2 (2 * C + j) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem bigM_pow (n : ℕ) : ∃ c, bigM n = 2 ^ c := ⟨_, rfl⟩

theorem cellLen_eq (n C : ℕ) : cellLen n C * 2 ^ cellDepth C = 4 * bigM n ∨
    (8 * bigM n ≤ 2 ^ cellDepth C ∧ cellLen n C = 0) := by
  obtain ⟨c, hc⟩ := bigM_pow n
  unfold cellLen
  rw [hc]
  by_cases h : cellDepth C ≤ c + 2
  · left
    have : 4 * 2 ^ c = 2 ^ (c + 2 - cellDepth C) * 2 ^ cellDepth C := by
      rw [← pow_add, Nat.sub_add_cancel h, pow_add]; ring
    rw [this, Nat.mul_div_cancel _ (by positivity)]
  · right
    have : 4 * 2 ^ c < 2 ^ cellDepth C := by
      calc 4 * 2 ^ c = 2 ^ (c + 2) := by rw [pow_add]; ring
        _ < 2 ^ cellDepth C := Nat.pow_lt_pow_right (by norm_num) (by omega)
    refine ⟨?_, Nat.div_eq_of_lt this⟩
    calc 8 * 2 ^ c = 2 ^ (c + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ cellDepth C := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem cell_lt (C : ℕ) (hC : 1 ≤ C) : C < 2 * 2 ^ cellDepth C := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C
  unfold cellDepth; rw [pow_succ] at this; linarith

theorem cell_ge (C : ℕ) (hC : 1 ≤ C) : 2 ^ cellDepth C ≤ C :=
  Nat.pow_log_le_self 2 (by omega)

theorem cellLen_pos (n C : ℕ) (hC : 1 ≤ C) (hK : C < 8 * bigM n) : 1 ≤ cellLen n C := by
  rcases cellLen_eq n C with h | ⟨h1, -⟩
  · by_contra h0; push Not at h0
    have : cellLen n C = 0 := by omega
    rw [this] at h; have := bigM_pos n; simp at h; omega
  · have := cell_ge C hC; omega
where bigM_pos (n : ℕ) : 1 ≤ bigM n := Nat.one_le_two_pow

theorem lt_4M_of_len (n C : ℕ) (hC : 1 ≤ C) (h2 : 2 ≤ cellLen n C) : C < 4 * bigM n := by
  rcases cellLen_eq n C with h | ⟨h1, h0⟩
  · have := cell_lt C hC
    nlinarith
  · omega

theorem cellLo_bd (n C : ℕ) (hC : 1 ≤ C) :
    -2 * (bigM n : ℤ) ≤ cellLo n C ∧ cellHi n C ≤ 2 * (bigM n : ℤ) := by
  have h1 := cell_lt C hC
  have h2 := cell_ge C hC
  have hlen := cellLen_eq n C
  unfold cellHi cellLo
  have hsub : ((C - 2 ^ cellDepth C : ℕ) : ℤ) = (C : ℤ) - 2 ^ cellDepth C := by
    push_cast [Nat.cast_sub h2]; ring
  rw [hsub]
  have hp : (0 : ℤ) < 2 ^ cellDepth C := by positivity
  have hC' : (C : ℤ) < 2 * 2 ^ cellDepth C := by exact_mod_cast h1
  have hC'' : (2 : ℤ) ^ cellDepth C ≤ C := by exact_mod_cast h2
  have hl0 : (0 : ℤ) ≤ cellLen n C := by positivity
  constructor
  · nlinarith
  · rcases hlen with h | ⟨-, h0⟩
    · have h' : (cellLen n C : ℤ) * 2 ^ cellDepth C = 4 * bigM n := by exact_mod_cast h
      nlinarith
    · rw [h0]; push_cast; have := (Nat.cast_nonneg (bigM n) : (0:ℤ) ≤ bigM n); nlinarith

theorem descend_ge (n : ℕ) (a b : ℤ) : ∀ fuel C, C ≤ descend n a b fuel C
  | 0, C => by simp [descend]
  | fuel + 1, C => by
    unfold descend
    split_ifs
    · exact le_trans (by omega) (descend_ge n a b fuel (2 * C))
    · exact le_trans (by omega) (descend_ge n a b fuel (2 * C + 1))
    · exact le_rfl

theorem anchor_pos (S : Setup n) (v : Fin n) : 1 ≤ anchor S v := by
  unfold anchor
  refine le_trans ?_ (descend_ge _ _ _ _ _)
  unfold home
  have := Nat.one_le_two_pow (n := Nat.log 2 (4 * bigM n) - Nat.log 2 (homeLen S v))
  omega

theorem anchor_lt (S : Setup n) (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (v : Fin n)
    (hv : ¬ Rejected S v) : anchor S v < 4 * bigM n :=
  lt_4M_of_len n _ (anchor_pos S v) (lemma_4_5 S hb hθ v hv).1.2.2.2

theorem groups_iff (S : Setup n) (g : Fin n) : g ∈ groups S ↔ ¬ Rejected S g ∧ rep S g = g := by
  have hg : g ∈ groupOf S g ↔ ¬ Rejected S g := by unfold groupOf; simp
  unfold groups IsGroupRep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hne : (groupOf S g).Nonempty := ⟨g, hg.2 h1⟩
    unfold rep; rw [dif_pos hne]
    exact le_antisymm (Finset.min'_le _ _ (hg.2 h1)) (h2 _ (Finset.min'_mem _ _))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun u hu => ?_⟩
    have hne : (groupOf S g).Nonempty := ⟨g, hg.2 h1⟩
    unfold rep at h2; rw [dif_pos hne] at h2
    rw [← h2]; exact Finset.min'_le _ _ hu

theorem notRej_of_groups {S : Setup n} {g : Fin n} (h : g ∈ groups S) : ¬ Rejected S g :=
  ((groups_iff S g).1 h).1

theorem meets_iff (S : Setup n) (g : Fin n) (X : ℕ) (hAB : A S g < B S g)
    (hX : cellLo n X < cellHi n X) :
    Meets S g X ↔ A S g < cellHi n X ∧ cellLo n X < B S g := by
  unfold Meets
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    constructor
    · have : (A S g : ℝ) < cellHi n X := by linarith
      exact_mod_cast this
    · have : (cellLo n X : ℝ) < B S g := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (A S g : ℝ) < cellHi n X := by exact_mod_cast h1
    have h2' : (cellLo n X : ℝ) < B S g := by exact_mod_cast h2
    have hAB' : (A S g : ℝ) < B S g := by exact_mod_cast hAB
    have hX' : (cellLo n X : ℝ) < cellHi n X := by exact_mod_cast hX
    by_cases hc : (cellLo n X : ℝ) < A S g
    · exact ⟨A S g, le_rfl, hAB'.le, hc, h1'⟩
    · push Not at hc
      refine ⟨((cellLo n X : ℝ) + min (B S g : ℝ) (cellHi n X)) / 2, ?_, ?_, ?_, ?_⟩
      · have : (cellLo n X : ℝ) < min (B S g : ℝ) (cellHi n X) := lt_min h2' hX'
        linarith
      · have := min_le_left (B S g : ℝ) (cellHi n X); linarith
      · have : (cellLo n X : ℝ) < min (B S g : ℝ) (cellHi n X) := lt_min h2' hX'
        linarith
      · have := min_le_right (B S g : ℝ) (cellHi n X); linarith

theorem recent_iff (S : Setup n) (X : ℕ) (g : Fin n) :
    g ∈ recent S X ↔ g ∈ groups S ∧
      ∃ k, 1 ≤ k ∧ k < 2 * S.b ∧ X / 2 ^ k = anchor S g ∧ Meets S g X := by
  unfold recent IsProperAncestor age cellDepth
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hg, ⟨k, hk, hX⟩, hage, hm⟩
    have := log_add_of_div (anchor_pos S g) hX
    exact ⟨hg, k, hk, by omega, hX, hm⟩
  · rintro ⟨hg, k, hk1, hk2, hX, hm⟩
    have := log_add_of_div (anchor_pos S g) hX
    exact ⟨hg, ⟨k, hk1, hX⟩, by omega, hm⟩

theorem old_iff (S : Setup n) (X : ℕ) (g : Fin n) :
    g ∈ old S X ↔ g ∈ groups S ∧
      ∃ k, 1 ≤ k ∧ 2 * S.b ≤ k ∧ X / 2 ^ k = anchor S g ∧ Meets S g X := by
  unfold old IsProperAncestor age cellDepth
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hg, ⟨k, hk, hX⟩, hage, hm⟩
    have := log_add_of_div (anchor_pos S g) hX
    exact ⟨hg, k, hk, by omega, hX, hm⟩
  · rintro ⟨hg, k, hk1, hk2, hX, hm⟩
    have := log_add_of_div (anchor_pos S g) hX
    exact ⟨hg, ⟨k, hk1, hX⟩, by omega, hm⟩

noncomputable def kk (S : Setup n) (C : ℕ) (g : Fin n) : ℤ :=
  (cellDepth C : ℤ) - cellDepth (anchor S g)

def cnd (S : Setup n) (C : ℕ) (g : Fin n) : Prop :=
  0 ≤ kk S C g ∧ kk S C g ≤ 2 * (S.b : ℤ) - 1 ∧ C / 2 ^ (kk S C g).toNat = anchor S g

theorem kk_eq {S : Setup n} {C k : ℕ} {g : Fin n} (h : C / 2 ^ k = anchor S g) :
    kk S C g = k := by
  have := log_add_of_div (anchor_pos S g) h
  unfold kk cellDepth; omega

theorem own_iff' (S : Setup n) (C : ℕ) (g : Fin n) (hb : 1 ≤ S.b) :
    g ∈ own S C ↔ g ∈ groups S ∧ cnd S C g ∧ kk S C g = 0 := by
  unfold own; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hg, hC⟩
    have : kk S C g = 0 := by unfold kk; rw [hC]; ring
    refine ⟨hg, ⟨by omega, by omega, by rw [this]; simp [hC]⟩, this⟩
  · rintro ⟨hg, ⟨-, -, h⟩, h0⟩
    rw [h0] at h; simp at h; exact ⟨hg, h.symm⟩

theorem rec_iff' (S : Setup n) (C : ℕ) (g : Fin n) :
    g ∈ recent S C ↔ g ∈ groups S ∧ cnd S C g ∧ kk S C g ≠ 0 ∧ Meets S g C := by
  rw [recent_iff]
  constructor
  · rintro ⟨hg, k, hk1, hk2, hX, hm⟩
    have := kk_eq hX
    refine ⟨hg, ⟨by omega, by omega, by rw [this]; simpa using hX⟩, by omega, hm⟩
  · rintro ⟨hg, ⟨h0, h1, hX⟩, hne, hm⟩
    exact ⟨hg, (kk S C g).toNat, by omega, by omega, hX, hm⟩

theorem recc_iff' (S : Setup n) (C j : ℕ) (hj : j < 2) (g : Fin n) :
    g ∈ recent S (2 * C + j) ↔ g ∈ groups S ∧ cnd S C g ∧ kk S C g < 2 * (S.b : ℤ) - 1 ∧
      Meets S g (2 * C + j) := by
  rw [recent_iff]
  constructor
  · rintro ⟨hg, k, hk1, hk2, hX, hm⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [child_div C k' j hj] at hX
    have := kk_eq hX
    refine ⟨hg, ⟨by omega, by omega, by rw [this]; simpa using hX⟩, by omega, hm⟩
  · rintro ⟨hg, ⟨h0, h1, hX⟩, hlt, hm⟩
    refine ⟨hg, (kk S C g).toNat + 1, by omega, by omega, ?_, hm⟩
    rw [child_div C _ j hj]; exact hX

theorem on_iff' (S : Setup n) (C j : ℕ) (hj : j < 2) (g : Fin n) (hb : 4 ≤ S.b)
    (hθ : S.θ < 2 * bigM n) (hC : IsCell n C) (hl : ¬ IsLeaf n C) :
    g ∈ old S (2 * C + j) \ old S C ↔ g ∈ groups S ∧ cnd S C g ∧
      kk S C g = 2 * (S.b : ℤ) - 1 ∧ Meets S g (2 * C + j) := by
  constructor
  · intro hmem
    have h49 := ((lemma_4_9 S hb hθ C hC).1 (2 * C + j) hl (by omega)).2.1.2 hmem
    rw [rec_iff'] at h49
    obtain ⟨hg, ⟨h0, h1, hX⟩, -, -⟩ := h49
    have ho := (Finset.mem_sdiff.1 hmem).1
    rw [old_iff] at ho
    obtain ⟨-, k, hk1, hk2, hX2, hm⟩ := ho
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [child_div C k' j hj] at hX2
    have := kk_eq hX2
    refine ⟨hg, ⟨h0, h1, hX⟩, by omega, hm⟩
  · rintro ⟨hg, ⟨h0, h1, hX⟩, heq, hm⟩
    refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · rw [old_iff]
      refine ⟨hg, (kk S C g).toNat + 1, by omega, by omega, ?_, hm⟩
      rw [child_div C _ j hj]; exact hX
    · rw [old_iff]
      rintro ⟨-, k, hk1, hk2, hX2, -⟩
      have := kk_eq hX2
      omega

theorem sort_filter (X : Finset (Fin n)) :
    (List.finRange n).filter (fun g => decide (g ∈ X)) = X.sort (· ≤ ·) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.sortedLT_finRange n).pairwise.filter _
  · exact (Finset.sortedLT_sort X).pairwise
  · intro a; simp

theorem Ends.dh_seqR {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T T₁ T₂ : ℕ}
    {Q : State → Prop} {s₁ s₂ : Stmt} (R : State → Prop) (h₁ : Ends lim P d s₁ σ T₁ R)
    (h₂ : ∀ σ', R σ' → Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q :=
  Ends.mono (Ends.seq' (Ends.mono h₁ le_rfl h₂)) hT (fun _ h => h)

noncomputable def Xset (S : Setup n) (C : ℕ) : ℕ → Finset (Fin n)
  | 0 => own S C
  | 1 => recent S C
  | 2 => if IsLeaf n C then ∅ else recent S (2 * C)
  | 3 => if IsLeaf n C then ∅ else recent S (2 * C + 1)
  | 4 => if IsLeaf n C then ∅ else old S (2 * C) \ old S C
  | 5 => if IsLeaf n C then ∅ else old S (2 * C + 1) \ old S C
  | _ => ∅

def meetL (m lo hi : ℕ) : Stmt :=
  .seq (.set m (dhC 0))
    (.ite (.lt (dhV 22) (dhV hi)) (.ite (.lt (dhV lo) (dhV 23)) (.set m (dhC 1)) .skip) .skip)

theorem meetL_spec {lim : Limits} {P : Program} {d : ℕ} {σ : State} {m lo hi : ℕ} {T : ℕ}
    (hw : 1 ≤ lim.word) (hT : 14 ≤ T) (hm : m ≠ 22 ∧ m ≠ 23 ∧ m ≠ lo ∧ m ≠ hi) :
    Ends lim P d (meetL m lo hi) σ T (fun σ' => σ'.mem = σ.mem ∧
      (∀ x, x ≠ m → σ'.loc x = σ.loc x) ∧
      σ'.loc m = bit (σ.loc 22 < σ.loc hi ∧ σ.loc lo < σ.loc 23)) := by
  obtain ⟨e1, e2, e3, e4⟩ := hm
  have hv : ∀ v : ℤ, (σ.setv m v).loc 22 = σ.loc 22 ∧ (σ.setv m v).loc 23 = σ.loc 23 ∧
      (σ.setv m v).loc lo = σ.loc lo ∧ (σ.setv m v).loc hi = σ.loc hi := by
    intro v; simp [Function.update_apply, Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4]
  unfold meetL
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  obtain ⟨v1, v2, v3, v4⟩ := hv ((0 : ℕ) : ℤ)
  refine Ends.iteL (by simp) (by simp; omega) (fun h1 => ?_) (fun h1 => ?_)
  · simp only [Cond.Holds, Expr.val, dhV, v1, v4] at h1
    refine Ends.iteL (by simp) (by simp; omega) (fun h2 => ?_) (fun h2 => ?_)
    · simp only [Cond.Holds, Expr.val, dhV, v2, v3] at h2
      refine Ends.setL (by simp; omega) (by simp; omega) ?_
      refine ⟨by simp, fun x hx => by simp [hx], ?_⟩
      simp [bit]; exact ⟨h1, h2⟩
    · simp only [Cond.Holds, Expr.val, dhV, v2, v3] at h2
      refine Ends.skip' ⟨by simp, fun x hx => by simp [hx], ?_⟩
      simp [bit]; exact fun _ => not_lt.1 h2
  · simp only [Cond.Holds, Expr.val, dhV, v1, v4] at h1
    refine Ends.skip' ⟨by simp, fun x hx => by simp [hx], ?_⟩
    simp [bit]; exact fun h => absurd h h1

theorem bit_congr {p q : Prop} (h : p ↔ q) : bit p = bit q := by
  unfold bit; by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by unfold bit; rw [if_pos h]
theorem bit_false {p : Prop} (h : ¬ p) : bit p = 0 := by unfold bit; rw [if_neg h]

structure ClsFacts (S : Setup n) (C : ℕ) (g : Fin n) : Prop where
  fo : g ∈ own S C ↔ kk S C g = 0
  fr : g ∈ recent S C ↔ kk S C g ≠ 0 ∧ A S g < cellHi n C ∧ cellLo n C < B S g
  frc : ∀ j < 2, ¬ IsLeaf n C → (g ∈ recent S (2 * C + j) ↔
    kk S C g < 2 * (S.b : ℤ) - 1 ∧ A S g < cellHi n (2 * C + j) ∧ cellLo n (2 * C + j) < B S g)
  fon : ∀ j < 2, ¬ IsLeaf n C → (g ∈ old S (2 * C + j) \ old S C ↔
    ¬ kk S C g < 2 * (S.b : ℤ) - 1 ∧ A S g < cellHi n (2 * C + j) ∧ cellLo n (2 * C + j) < B S g)

theorem clsFacts (S : Setup n) (C : ℕ) (g : Fin n) (hg : g ∈ groups S) (hc : cnd S C g)
    (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (hC : IsCell n C) (hAB : A S g < B S g)
    (hlo : cellLo n C < cellHi n C)
    (hlo' : ¬ IsLeaf n C → ∀ j < 2, cellLo n (2 * C + j) < cellHi n (2 * C + j)) :
    ClsFacts S C g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [own_iff' S C g (by omega)]; tauto
  · rw [rec_iff', meets_iff S g C hAB hlo]; tauto
  · intro j hj hl
    rw [recc_iff' S C j hj, meets_iff S g _ hAB (hlo' hl j hj)]; tauto
  · intro j hj hl
    rw [on_iff' S C j hj g hb hθ hC hl, meets_iff S g _ hAB (hlo' hl j hj)]
    have := hc.2.1
    constructor
    · rintro ⟨-, -, h, hm⟩; exact ⟨by omega, hm⟩
    · rintro ⟨h, hm⟩; exact ⟨hg, hc, by omega, hm⟩

theorem setv_self (σ : State) (x : ℕ) (v : ℤ) : (σ.setv x v).loc x = v := by simp
theorem setv_ne (σ : State) {x y : ℕ} (v : ℤ) (h : y ≠ x) : (σ.setv x v).loc y = σ.loc y := by
  simp [Function.update_of_ne h]

theorem xset_nl {S : Setup n} {C : ℕ} (hl : ¬ IsLeaf n C) :
    Xset S C 2 = recent S (2 * C) ∧ Xset S C 3 = recent S (2 * C + 1) ∧
    Xset S C 4 = old S (2 * C) \ old S C ∧ Xset S C 5 = old S (2 * C + 1) \ old S C := by
  simp [Xset, hl]

theorem xset_l {S : Setup n} {C : ℕ} (hl : IsLeaf n C) :
    Xset S C 2 = ∅ ∧ Xset S C 3 = ∅ ∧ Xset S C 4 = ∅ ∧ Xset S C 5 = ∅ := by
  simp [Xset, hl]

def FlagsOK (S : Setup n) (C : ℕ) (g : Fin n) (σ : State) : Prop :=
  σ.loc 12 = bit (g ∈ Xset S C 0) ∧ σ.loc 13 = bit (g ∈ Xset S C 1) ∧
  σ.loc 14 = bit (g ∈ Xset S C 2) ∧ σ.loc 15 = bit (g ∈ Xset S C 3) ∧
  σ.loc 16 = bit (g ∈ Xset S C 4) ∧ σ.loc 17 = bit (g ∈ Xset S C 5)

def clsNL : Stmt :=
  .seq (meetL 24 31 32) (.seq (meetL 25 33 34)
    (.ite (.lt (dhV 21) (dhV 27)) (.seq (.set 14 (dhV 24)) (.set 15 (dhV 25)))
      (.seq (.set 16 (dhV 24)) (.set 17 (dhV 25)))))

set_option maxHeartbeats 1000000 in
theorem clsNL_spec {lim : Limits} {P : Program} {d : ℕ} {S : Setup n} {C : ℕ} {σ : State}
    {g : Fin n} {T : ℕ} (hT : 40 ≤ T) (hw : 1 ≤ lim.word) (hF : ClsFacts S C g)
    (hl : ¬ IsLeaf n C)
    (h22 : σ.loc 22 = A S g) (h23 : σ.loc 23 = B S g)
    (h21 : σ.loc 21 = kk S C g) (h27 : σ.loc 27 = 2 * (S.b : ℤ) - 1)
    (c31 : σ.loc 31 = cellLo n (2 * C)) (c32 : σ.loc 32 = cellHi n (2 * C))
    (c33 : σ.loc 33 = cellLo n (2 * C + 1)) (c34 : σ.loc 34 = cellHi n (2 * C + 1))
    (f14 : σ.loc 14 = 0) (f15 : σ.loc 15 = 0) (f16 : σ.loc 16 = 0) (f17 : σ.loc 17 = 0) :
    Ends lim P d clsNL σ T (fun σ' => σ'.mem = σ.mem ∧
      (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 24 → x ≠ 25 → σ'.loc x = σ.loc x) ∧
      σ'.loc 14 = bit (g ∈ Xset S C 2) ∧ σ'.loc 15 = bit (g ∈ Xset S C 3) ∧
      σ'.loc 16 = bit (g ∈ Xset S C 4) ∧ σ'.loc 17 = bit (g ∈ Xset S C 5)) := by
  obtain ⟨x2, x3, x4, x5⟩ := xset_nl (S := S) hl
  rw [x2, x3, x4, x5]
  have r0 := hF.frc 0 (by norm_num) hl
  have r1 := hF.frc 1 (by norm_num) hl
  have o0 := hF.fon 0 (by norm_num) hl
  have o1 := hF.fon 1 (by norm_num) hl
  simp only [Nat.add_zero] at r0 o0
  unfold clsNL
  refine Ends.dh_seqR (T₁ := 14) (T₂ := T - 14) _
    (meetL_spec hw (by norm_num) (by norm_num)) (fun σ2 hR2 => ?_) (by omega)
  obtain ⟨hm2, e2, b24⟩ := hR2
  refine Ends.dh_seqR (T₁ := 14) (T₂ := T - 14 - 14) _
    (meetL_spec hw (by norm_num) (by norm_num)) (fun σ3 hR3 => ?_) (by omega)
  obtain ⟨hm3, e3, b25⟩ := hR3
  have q : ∀ x, x ≠ 24 → x ≠ 25 → σ3.loc x = σ.loc x := fun x h3 h4 => by
    rw [e3 x h4, e2 x h3]
  have q24 : σ3.loc 24 = bit (A S g < cellHi n (2 * C) ∧ cellLo n (2 * C) < B S g) := by
    rw [e3 24 (by norm_num), b24, h22, h23, c31, c32]
  have q25 : σ3.loc 25 = bit (A S g < cellHi n (2 * C + 1) ∧ cellLo n (2 * C + 1) < B S g) := by
    rw [b25, e2 22 (by norm_num), e2 23 (by norm_num), e2 33 (by norm_num),
      e2 34 (by norm_num), h22, h23, c33, c34]
  have q14 := q 14 (by norm_num) (by norm_num)
  have q15 := q 15 (by norm_num) (by norm_num)
  have q16 := q 16 (by norm_num) (by norm_num)
  have q17 := q 17 (by norm_num) (by norm_num)
  refine Ends.iteL (by simp) (by simp; omega) (fun hk => ?_) (fun hk => ?_)
  · simp only [Cond.Holds, Expr.val, dhV, q 21 (by norm_num) (by norm_num),
      q 27 (by norm_num) (by norm_num), h21, h27] at hk
    refine Ends.setB (by simp) (by simp; omega) ?_
    refine Ends.setL (by simp) (by simp; omega) ⟨by simp [hm3, hm2], fun x a1 a2 a3 a4 a5 a6 => ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [setv_ne _ _ a2, setv_ne _ _ a1, q x a5 a6]
    · rw [setv_ne _ _ (by norm_num), setv_self]; simp only [Expr.val, dhV]
      rw [q24]; exact bit_congr ⟨fun h => r0.2 ⟨hk, h⟩, fun h => (r0.1 h).2⟩
    · rw [setv_self]; simp only [Expr.val, dhV, setv_ne _ _ (by norm_num : (25:ℕ) ≠ 14)]
      rw [q25]; exact bit_congr ⟨fun h => r1.2 ⟨hk, h⟩, fun h => (r1.1 h).2⟩
    · rw [setv_ne _ _ (by norm_num), setv_ne _ _ (by norm_num), q16, f16,
        bit_false (fun h => (o0.1 h).1 hk)]
    · rw [setv_ne _ _ (by norm_num), setv_ne _ _ (by norm_num), q17, f17,
        bit_false (fun h => (o1.1 h).1 hk)]
  · simp only [Cond.Holds, Expr.val, dhV, q 21 (by norm_num) (by norm_num),
      q 27 (by norm_num) (by norm_num), h21, h27] at hk
    refine Ends.setB (by simp) (by simp; omega) ?_
    refine Ends.setL (by simp) (by simp; omega) ⟨by simp [hm3, hm2], fun x a1 a2 a3 a4 a5 a6 => ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [setv_ne _ _ a4, setv_ne _ _ a3, q x a5 a6]
    · rw [setv_ne _ _ (by norm_num), setv_ne _ _ (by norm_num), q14, f14,
        bit_false (fun h => hk (r0.1 h).1)]
    · rw [setv_ne _ _ (by norm_num), setv_ne _ _ (by norm_num), q15, f15,
        bit_false (fun h => hk (r1.1 h).1)]
    · rw [setv_ne _ _ (by norm_num), setv_self]; simp only [Expr.val, dhV]
      rw [q24]; exact bit_congr ⟨fun h => o0.2 ⟨hk, h⟩, fun h => (o0.1 h).2⟩
    · rw [setv_self]; simp only [Expr.val, dhV, setv_ne _ _ (by norm_num : (25:ℕ) ≠ 16)]
      rw [q25]; exact bit_congr ⟨fun h => o1.2 ⟨hk, h⟩, fun h => (o1.1 h).2⟩

def clsTail : Stmt :=
  .seq (.ite (.eq (dhV 21) (dhC 0)) (.set 12 (dhC 1))
      (.ite (.lt (dhV 22) (dhV 30)) (.ite (.lt (dhV 29) (dhV 23)) (.set 13 (dhC 1)) .skip) .skip))
    (.ite (.eq (dhV 28) (dhC 1)) .skip clsNL)

set_option maxHeartbeats 1000000 in
theorem clsTail_spec {lim : Limits} {P : Program} {d : ℕ} {S : Setup n} {C : ℕ} {σ : State}
    {g : Fin n} {T : ℕ} (hT : 60 ≤ T) (hw : 1 ≤ lim.word) (hF : ClsFacts S C g)
    (h22 : σ.loc 22 = A S g) (h23 : σ.loc 23 = B S g)
    (h21 : σ.loc 21 = kk S C g) (h27 : σ.loc 27 = 2 * (S.b : ℤ) - 1)
    (h28 : σ.loc 28 = bit (IsLeaf n C))
    (h29 : σ.loc 29 = cellLo n C) (h30 : σ.loc 30 = cellHi n C)
    (hch : ¬ IsLeaf n C → σ.loc 31 = cellLo n (2 * C) ∧ σ.loc 32 = cellHi n (2 * C) ∧
      σ.loc 33 = cellLo n (2 * C + 1) ∧ σ.loc 34 = cellHi n (2 * C + 1))
    (f12 : σ.loc 12 = 0) (f13 : σ.loc 13 = 0) (f14 : σ.loc 14 = 0) (f15 : σ.loc 15 = 0)
    (f16 : σ.loc 16 = 0) (f17 : σ.loc 17 = 0) :
    Ends lim P d clsTail σ T (fun σ' => σ'.mem = σ.mem ∧
      (∀ x, (x < 12 ∨ (18 ≤ x ∧ x < 24) ∨ 26 ≤ x) → σ'.loc x = σ.loc x) ∧
      FlagsOK S C g σ') := by
  unfold clsTail
  refine Ends.dh_seqR (T₁ := 15) (T₂ := T - 15) (fun σ1 => σ1.mem = σ.mem ∧ (∀ x, x ≠ 12 → x ≠ 13 →
      σ1.loc x = σ.loc x) ∧ σ1.loc 12 = bit (g ∈ own S C) ∧ σ1.loc 13 = bit (g ∈ recent S C))
    ?_ ?_ (by omega)
  · refine Ends.iteL (by simp; omega) (by simp) (fun h1 => ?_) (fun h1 => ?_)
    · simp only [Cond.Holds, Expr.val, dhV, dhC, h21, Nat.cast_zero] at h1
      refine Ends.setL (by simp; omega) (by simp) ⟨by simp, fun x hx _ => by simp [hx], ?_, ?_⟩
      · simp [bit_true (hF.fo.2 h1)]
      · simp [f13, bit_false (fun h => (hF.fr.1 h).1 h1)]
    · simp only [Cond.Holds, Expr.val, dhV, dhC, h21, Nat.cast_zero] at h1
      have hno : bit (g ∈ own S C) = 0 := bit_false (fun h => h1 (hF.fo.1 h))
      refine Ends.iteL (by simp) (by simp) (fun h2 => ?_) (fun h2 => ?_)
      · simp only [Cond.Holds, Expr.val, dhV, h22, h30] at h2
        refine Ends.iteL (by simp) (by simp) (fun h3 => ?_) (fun h3 => ?_)
        · simp only [Cond.Holds, Expr.val, dhV, h23, h29] at h3
          refine Ends.setL (by simp; omega) (by simp) ⟨by simp, fun x hx hx' => by simp [hx'], ?_, ?_⟩
          · simp [f12, hno]
          · simp [bit_true (hF.fr.2 ⟨h1, h2, h3⟩)]
        · simp only [Cond.Holds, Expr.val, dhV, h23, h29] at h3
          exact Ends.skip' ⟨rfl, fun x _ _ => rfl, by rw [f12, hno],
            by rw [f13, bit_false (fun h => h3 (hF.fr.1 h).2.2)]⟩
      · simp only [Cond.Holds, Expr.val, dhV, h22, h30] at h2
        exact Ends.skip' ⟨rfl, fun x _ _ => rfl, by rw [f12, hno],
          by rw [f13, bit_false (fun h => h2 (hF.fr.1 h).2.1)]⟩
  · rintro σ1 ⟨hm1, e, b12, b13⟩
    refine Ends.iteL (by simp; omega) (by simp; omega) (fun hl => ?_) (fun hl => ?_)
    · simp only [Cond.Holds, Expr.val, dhV, dhC, e 28 (by norm_num) (by norm_num), h28] at hl
      have hl' : IsLeaf n C := by
        by_contra hc; rw [bit_false hc] at hl; norm_num at hl
      obtain ⟨x2, x3, x4, x5⟩ := xset_l (S := S) hl'
      refine Ends.skip' ⟨hm1, fun x hx => e x (by omega) (by omega), b12, b13, ?_, ?_, ?_, ?_⟩
      · rw [x2, e 14 (by norm_num) (by norm_num), f14, bit_false (by simp)]
      · rw [x3, e 15 (by norm_num) (by norm_num), f15, bit_false (by simp)]
      · rw [x4, e 16 (by norm_num) (by norm_num), f16, bit_false (by simp)]
      · rw [x5, e 17 (by norm_num) (by norm_num), f17, bit_false (by simp)]
    · simp only [Cond.Holds, Expr.val, dhV, dhC, e 28 (by norm_num) (by norm_num), h28] at hl
      have hl' : ¬ IsLeaf n C := by
        intro hc; rw [bit_true hc] at hl; exact hl rfl
      obtain ⟨c31, c32, c33, c34⟩ := hch hl'
      refine Ends.mono (clsNL_spec (T := 40) (by norm_num) hw hF hl'
        (by rw [e 22 (by norm_num) (by norm_num), h22]) (by rw [e 23 (by norm_num) (by norm_num), h23])
        (by rw [e 21 (by norm_num) (by norm_num), h21]) (by rw [e 27 (by norm_num) (by norm_num), h27])
        (by rw [e 31 (by norm_num) (by norm_num), c31]) (by rw [e 32 (by norm_num) (by norm_num), c32])
        (by rw [e 33 (by norm_num) (by norm_num), c33]) (by rw [e 34 (by norm_num) (by norm_num), c34])
        (by rw [e 14 (by norm_num) (by norm_num), f14]) (by rw [e 15 (by norm_num) (by norm_num), f15])
        (by rw [e 16 (by norm_num) (by norm_num), f16]) (by rw [e 17 (by norm_num) (by norm_num), f17]))
        (by simp; omega) ?_
      rintro σ' ⟨hm', e', a14, a15, a16, a17⟩
      refine ⟨by rw [hm', hm1], fun x hx => ?_, ?_, ?_, a14, a15, a16, a17⟩
      · rw [e' x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          e x (by omega) (by omega)]
      · rw [e' 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), b12]; rfl
      · rw [e' 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), b13]; rfl

theorem depth_le (C : ℕ) (hC : 1 ≤ C) : cellDepth C ≤ C :=
  le_trans (Nat.lt_two_pow_self).le (cell_ge C hC)

theorem mem_xset {S : Setup n} {C : ℕ} {g : Fin n} {j : ℕ} (hj : j < 6) (hb : 4 ≤ S.b)
    (hθ : S.θ < 2 * bigM n) (hC : IsCell n C) (h : g ∈ Xset S C j) :
    g ∈ groups S ∧ cnd S C g := by
  interval_cases j
  · exact ((own_iff' S C g (by omega)).1 h).imp_right And.left
  · exact ((rec_iff' S C g).1 h).imp_right And.left
  · simp only [Xset] at h; split_ifs at h with hl
    · simp at h
    · have := (recc_iff' S C 0 (by norm_num) g).1 (by simpa using h); exact ⟨this.1, this.2.1⟩
  · simp only [Xset] at h; split_ifs at h with hl
    · simp at h
    · have := (recc_iff' S C 1 (by norm_num) g).1 h; exact ⟨this.1, this.2.1⟩
  · simp only [Xset] at h; split_ifs at h with hl
    · simp at h
    · have := (on_iff' S C 0 (by norm_num) g hb hθ hC hl).1 (by simpa using h)
      exact ⟨this.1, this.2.1⟩
  · simp only [Xset] at h; split_ifs at h with hl
    · simp at h
    · have := (on_iff' S C 1 (by norm_num) g hb hθ hC hl).1 h; exact ⟨this.1, this.2.1⟩

theorem flags_zero {S : Setup n} {C : ℕ} {g : Fin n} {σ : State}
    (h : ∀ j, j < 6 → g ∉ Xset S C j)
    (f12 : σ.loc 12 = 0) (f13 : σ.loc 13 = 0) (f14 : σ.loc 14 = 0) (f15 : σ.loc 15 = 0)
    (f16 : σ.loc 16 = 0) (f17 : σ.loc 17 = 0) : FlagsOK S C g σ :=
  ⟨by rw [f12, bit_false (h 0 (by norm_num))], by rw [f13, bit_false (h 1 (by norm_num))],
   by rw [f14, bit_false (h 2 (by norm_num))], by rw [f15, bit_false (h 3 (by norm_num))],
   by rw [f16, bit_false (h 4 (by norm_num))], by rw [f17, bit_false (h 5 (by norm_num))]⟩

def clsL : Stmt :=
  .seq (.set 36 (dhAdd (dhV 46) (dhV 18))) (.seq (.set 22 (.load (dhV 36)))
  (.seq (.set 36 (dhAdd (dhV 47) (dhV 18))) (.seq (.set 23 (.load (dhV 36))) clsTail)))

def innerL : Stmt :=
  .seq (.set 36 (dhAdd (dhV 45) (dhV 18))) (.seq (.set 20 (.load (dhV 36)))
  (.seq (.set 36 (dhAdd (dhV 48) (dhV 20))) (.seq (.set 19 (.load (dhV 36)))
  (.seq (.set 21 (dhSub (dhV 26) (dhV 19)))
  (.ite (.lt (dhV 21) (dhC 0)) .skip
    (.ite (.lt (dhV 27) (dhV 21)) .skip
      (.seq (.set 36 (dhAdd (dhV 35) (dhV 21))) (.seq (.set 19 (.load (dhV 36)))
        (.ite (.eq (dhV 19) (dhV 20)) clsL .skip)))))))))

def flagL : Stmt :=
  .seq (.set 12 (dhC 0)) (.seq (.set 13 (dhC 0)) (.seq (.set 14 (dhC 0)) (.seq (.set 15 (dhC 0))
  (.seq (.set 16 (dhC 0)) (.seq (.set 17 (dhC 0))
  (.seq (.set 36 (dhAdd (dhV 43) (dhV 18))) (.seq (.set 19 (.load (dhV 36)))
  (.ite (.eq (dhV 19) (dhC 0))
    (.seq (.set 36 (dhAdd (dhV 44) (dhV 18))) (.seq (.set 19 (.load (dhV 36)))
      (.ite (.eq (dhV 19) (dhV 18)) innerL .skip)))
    .skip))))))))

def KeepV (σ σ' : State) : Prop :=
  ∀ x, (x < 12 ∨ x = 18 ∨ 26 ≤ x) → x ≠ 36 → σ'.loc x = σ.loc x

set_option maxHeartbeats 1000000 in
theorem clsL_spec {lim : Limits} {P : Program} {d : ℕ} {S : Setup n} {C : ℕ} {σ : State}
    {g : Fin n} {T : ℕ} (hT : 74 ≤ T) (hw : 1 ≤ lim.word) (hF : ClsFacts S C g)
    (hspw : (lim.space : ℤ) ≤ lim.word) (hsp : vb n 10 + n ≤ lim.space)
    (h18 : σ.loc 18 = ((g : ℕ) : ℤ)) (h46 : σ.loc 46 = (vb n 9 : ℤ)) (h47 : σ.loc 47 = (vb n 10 : ℤ))
    (hA : σ.mem (vb n 9 + g) = A S g) (hB : σ.mem (vb n 10 + g) = B S g)
    (h21 : σ.loc 21 = kk S C g) (h27 : σ.loc 27 = 2 * (S.b : ℤ) - 1)
    (h28 : σ.loc 28 = bit (IsLeaf n C))
    (h29 : σ.loc 29 = cellLo n C) (h30 : σ.loc 30 = cellHi n C)
    (hch : ¬ IsLeaf n C → σ.loc 31 = cellLo n (2 * C) ∧ σ.loc 32 = cellHi n (2 * C) ∧
      σ.loc 33 = cellLo n (2 * C + 1) ∧ σ.loc 34 = cellHi n (2 * C + 1))
    (f12 : σ.loc 12 = 0) (f13 : σ.loc 13 = 0) (f14 : σ.loc 14 = 0) (f15 : σ.loc 15 = 0)
    (f16 : σ.loc 16 = 0) (f17 : σ.loc 17 = 0) :
    Ends lim P d clsL σ T (fun σ' => σ'.mem = σ.mem ∧ KeepV σ σ' ∧ FlagsOK S C g σ') := by
  have hgn := g.isLt
  have hsz : ((vb n 10 + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hv : (vb n 9 : ℤ) + n ≤ vb n 10 := by unfold vb; push_cast; nlinarith
  push_cast at hsz
  have hgz : ((g : ℕ) : ℤ) < n := by exact_mod_cast hgn
  unfold clsL
  refine Ends.setB (by simp [h46, h18, abs_le]; constructor <;> omega) (by simp; omega) ?_
  refine Ends.dh_ldB (vb n 9 + g) (by simp [h46, h18]) (by unfold vb at hsp ⊢; nlinarith)
    (by simp; omega) ?_
  refine Ends.setB (by simp [h47, h18, abs_le]; constructor <;> omega) (by simp; omega) ?_
  refine Ends.dh_ldB (vb n 10 + g) (by simp [h47, h18]) (by omega) (by simp; omega) ?_
  refine Ends.mono (clsTail_spec (T := 60) (by norm_num) hw hF (by simp [hA]) (by simp [hB])
    (by simp [h21]) (by simp [h27]) (by simp [h28]) (by simp [h29]) (by simp [h30])
    (fun hl => by obtain ⟨a, b, c, e⟩ := hch hl; simp [a, b, c, e])
    (by simp [f12]) (by simp [f13]) (by simp [f14]) (by simp [f15]) (by simp [f16]) (by simp [f17]))
    (by simp; omega) ?_
  rintro σ' ⟨hm, he, hfl⟩
  refine ⟨by simp [hm], fun x hx hx' => ?_, hfl⟩
  rw [he x (by omega)]
  simp only [State.setv_loc, Function.update_apply]
  rw [if_neg (by omega), if_neg hx', if_neg (by omega), if_neg hx']

set_option maxHeartbeats 1000000 in
theorem innerL_spec {lim : Limits} {P : Program} {d K : ℕ} {S : Setup n} {C : ℕ} {σ : State}
    {g : Fin n} {T : ℕ} (hT : 115 ≤ T) (hw : 1 ≤ lim.word)
    (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (hK : K = 8 * bigM n) (hC1 : 1 ≤ C) (hCK : C < K)
    (hg : g ∈ groups S)
    (hlo : cellLo n C < cellHi n C)
    (hlo' : ¬ IsLeaf n C → ∀ j < 2, cellLo n (2 * C + j) < cellHi n (2 * C + j))
    (hspw : (lim.space : ℤ) ≤ lim.word) (hsp : vb n 12 + n ≤ lim.space)
    (hsp2 : cb n K 2 + K ≤ lim.space) (hsp3 : upB n K + 2 * S.b + 8 ≤ lim.space)
    (h18 : σ.loc 18 = ((g : ℕ) : ℤ)) (h45 : σ.loc 45 = (vb n 11 : ℤ))
    (h46 : σ.loc 46 = (vb n 9 : ℤ)) (h47 : σ.loc 47 = (vb n 10 : ℤ))
    (h48 : σ.loc 48 = (cb n K 2 : ℤ)) (h35 : σ.loc 35 = (upB n K : ℤ))
    (h26 : σ.loc 26 = (cellDepth C : ℤ))
    (hANC : σ.mem (vb n 11 + g) = (anchor S g : ℤ))
    (hDEP : ∀ c, 1 ≤ c → c < K → σ.mem (cb n K 2 + c) = (cellDepth c : ℤ))
    (hUP : ∀ i, i ≤ 2 * S.b → σ.mem (upB n K + i) = ((C / 2 ^ i : ℕ) : ℤ))
    (hA : σ.mem (vb n 9 + g) = A S g) (hB : σ.mem (vb n 10 + g) = B S g)
    (h27 : σ.loc 27 = 2 * (S.b : ℤ) - 1)
    (h28 : σ.loc 28 = bit (IsLeaf n C))
    (h29 : σ.loc 29 = cellLo n C) (h30 : σ.loc 30 = cellHi n C)
    (hch : ¬ IsLeaf n C → σ.loc 31 = cellLo n (2 * C) ∧ σ.loc 32 = cellHi n (2 * C) ∧
      σ.loc 33 = cellLo n (2 * C + 1) ∧ σ.loc 34 = cellHi n (2 * C + 1))
    (f12 : σ.loc 12 = 0) (f13 : σ.loc 13 = 0) (f14 : σ.loc 14 = 0) (f15 : σ.loc 15 = 0)
    (f16 : σ.loc 16 = 0) (f17 : σ.loc 17 = 0) :
    Ends lim P d innerL σ T (fun σ' => σ'.mem = σ.mem ∧ KeepV σ σ' ∧ FlagsOK S C g σ') := by
  have hgn := g.isLt
  have hnr := notRej_of_groups hg
  have ha1 := anchor_pos S g
  have ha2 := anchor_lt S hb hθ g hnr
  have haK : anchor S g < K := by omega
  have hdα := depth_le (anchor S g) ha1
  have hdC := depth_le C hC1
  have hgz : ((g : ℕ) : ℤ) < n := by exact_mod_cast hgn
  have e1 : ((vb n 12 + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have e2 : ((cb n K 2 + K : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp2
  have e3 : ((upB n K + 2 * S.b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp3
  have e4 : ((vb n 11 : ℕ) : ℤ) + n ≤ vb n 12 := by unfold vb; push_cast; nlinarith
  have e5 : ((cellDepth C : ℕ) : ℤ) < K := by exact_mod_cast (by omega : cellDepth C < K)
  have e6 : ((cellDepth (anchor S g) : ℕ) : ℤ) < K := by exact_mod_cast (by omega : cellDepth (anchor S g) < K)
  have e7 : (K : ℤ) ≤ cb n K 2 + K := by push_cast; omega
  push_cast at e1 e2 e3
  have hnone : ∀ (σ' : State) (T' : ℕ), σ'.mem = σ.mem → KeepV σ σ' →
      (∀ x, 12 ≤ x → x < 18 → σ'.loc x = σ.loc x) → ¬ cnd S C g →
      Ends lim P d .skip σ' T' (fun σ'' => σ''.mem = σ.mem ∧ KeepV σ σ'' ∧
      FlagsOK S C g σ'') := by
    intro σ' T' hm hk hf hc
    refine Ends.skip' ⟨hm, hk, flags_zero (fun j hj hm => hc
      (mem_xset hj hb hθ ⟨hC1, by omega⟩ hm).2) (by rw [hf 12 (by norm_num) (by norm_num), f12])
      (by rw [hf 13 (by norm_num) (by norm_num), f13]) (by rw [hf 14 (by norm_num) (by norm_num), f14])
      (by rw [hf 15 (by norm_num) (by norm_num), f15]) (by rw [hf 16 (by norm_num) (by norm_num), f16])
      (by rw [hf 17 (by norm_num) (by norm_num), f17])⟩
  unfold innerL
  refine Ends.setB (by simp [h45, h18, abs_le]; constructor <;> omega) (by simp; omega) ?_
  refine Ends.dh_ldB (vb n 11 + g) (by simp [h45, h18]) (by unfold vb at hsp ⊢; omega)
    (by simp; omega) ?_
  refine Ends.setB (by simp [h48, hANC, abs_le]; constructor <;> omega) (by simp; omega) ?_
  refine Ends.dh_ldB (cb n K 2 + anchor S g) (by simp [h48, hANC]) (by omega) (by simp; omega) ?_
  refine Ends.setB (by simp [h26, hDEP _ ha1 haK, abs_le]; constructor <;> omega) (by simp; omega) ?_
  have hk : ∀ σ' : State, σ'.loc 21 = σ.loc 26 - σ.mem (cb n K 2 + anchor S g) →
      σ'.loc 21 = kk S C g := by
    intro σ' h; rw [h, h26, hDEP _ ha1 haK]; rfl
  refine Ends.iteL (by simp; omega) (by simp; omega) (fun h1 => ?_) (fun h1 => ?_)
  · refine hnone _ _ (by simp) (fun x hx hx' => ?_) (fun x hx hx' => ?_) (fun hc => ?_)
    · simp only [State.setv_loc, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg hx', if_neg (by omega), if_neg hx']
    · simp only [State.setv_loc, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    · simp only [Cond.Holds, Expr.val, dhV, dhC] at h1
      rw [hk _ (by simp)] at h1; exact absurd hc.1 (by omega)
  · refine Ends.iteL (by simp) (by simp; omega) (fun h2 => ?_) (fun h2 => ?_)
    · refine hnone _ _ (by simp) (fun x hx hx' => ?_) (fun x hx hx' => ?_) (fun hc => ?_)
      · simp only [State.setv_loc, Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg hx', if_neg (by omega), if_neg hx']
      · simp only [State.setv_loc, Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      · simp only [Cond.Holds, Expr.val, dhV] at h2
        rw [hk _ (by simp)] at h2; simp [h27] at h2; exact absurd hc.2.1 (by omega)
    · simp only [Cond.Holds, Expr.val, dhV, dhC] at h1 h2
      rw [hk _ (by simp)] at h1 h2
      simp [h27] at h1 h2
      have hk0 : ((kk S C g).toNat : ℤ) = kk S C g := Int.toNat_of_nonneg (by omega)
      have hk2 : (kk S C g).toNat ≤ 2 * S.b := by omega
      have hkd : kk S C g = (cellDepth C : ℤ) - cellDepth (anchor S g) := rfl
      have hk0' : ((kk S C g).toNat : ℤ) = (cellDepth C : ℤ) - cellDepth (anchor S g) := by
        rw [hk0, hkd]
      have h1' := h1; have h2' := h2
      rw [hkd] at h1' h2'
      refine Ends.setB (by simp [h35, h26, hDEP _ ha1 haK, abs_le]; constructor <;> omega)
        (by simp; omega) ?_
      refine Ends.dh_ldB (upB n K + (kk S C g).toNat) (by simp [h35, h26, hDEP _ ha1 haK, hk0'])
        (by omega) (by simp; omega) ?_
      refine Ends.iteL (by simp) (by simp; omega) (fun h3 => ?_) (fun h3 => ?_)
      · simp only [Cond.Holds, Expr.val, dhV, State.setv_loc, Function.update_apply] at h3
        norm_num at h3
        rw [hUP _ hk2, hANC] at h3
        have hc : cnd S C g := ⟨by omega, by omega, by exact_mod_cast h3⟩
        have hF := clsFacts S C g hg hc hb hθ ⟨hC1, by omega⟩ (lemma_4_3 S hb hθ g hnr).2.1.2.2
          hlo hlo'
        refine Ends.mono (clsL_spec (T := 74) (by norm_num) hw hF hspw (by unfold vb at hsp ⊢; omega)
          (by simp [h18]) (by simp [h46]) (by simp [h47]) (by simp [hA]) (by simp [hB])
          (by simp [h26, hDEP _ ha1 haK, hkd]) (by simp [h27]) (by simp [h28]) (by simp [h29]) (by simp [h30])
          (fun hl => by obtain ⟨a, b, c, e⟩ := hch hl; simp [a, b, c, e])
          (by simp [f12]) (by simp [f13]) (by simp [f14]) (by simp [f15]) (by simp [f16])
          (by simp [f17])) (by simp; omega) ?_
        rintro σ' ⟨hm, hke, hfl⟩
        refine ⟨by simp [hm], fun x hx hx' => ?_, hfl⟩
        rw [hke x hx hx']
        simp only [State.setv_loc, Function.update_apply]
        rw [if_neg (by omega), if_neg hx', if_neg (by omega), if_neg (by omega), if_neg hx',
          if_neg (by omega), if_neg hx']
      · refine hnone _ _ (by simp) (fun x hx hx' => ?_) (fun x hx hx' => ?_) (fun hc => ?_)
        · simp only [State.setv_loc, Function.update_apply]
          rw [if_neg (by omega), if_neg hx', if_neg (by omega), if_neg (by omega), if_neg hx',
            if_neg (by omega), if_neg hx']
        · simp only [State.setv_loc, Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · simp only [Cond.Holds, Expr.val, dhV, State.setv_loc, Function.update_apply] at h3
          norm_num at h3
          rw [hUP _ hk2, hANC] at h3
          exact h3 (by exact_mod_cast hc.2.2)

set_option maxHeartbeats 1000000 in
theorem flagL_spec {lim : Limits} {P : Program} {d K : ℕ} {S : Setup n} {C : ℕ} {σ : State}
    {g : Fin n} {T : ℕ} (hT : 150 ≤ T) (hw : 1 ≤ lim.word)
    (hb : 4 ≤ S.b) (hθ : S.θ < 2 * bigM n) (hK : K = 8 * bigM n) (hC1 : 1 ≤ C) (hCK : C < K)
    (hlo : cellLo n C < cellHi n C)
    (hlo' : ¬ IsLeaf n C → ∀ j < 2, cellLo n (2 * C + j) < cellHi n (2 * C + j))
    (hspw : (lim.space : ℤ) ≤ lim.word) (hsp : vb n 12 + n ≤ lim.space)
    (hsp2 : cb n K 2 + K ≤ lim.space) (hsp3 : upB n K + 2 * S.b + 8 ≤ lim.space)
    (h18 : σ.loc 18 = ((g : ℕ) : ℤ)) (h43 : σ.loc 43 = (vb n 8 : ℤ)) (h44 : σ.loc 44 = (vb n 12 : ℤ))
    (h45 : σ.loc 45 = (vb n 11 : ℤ))
    (h46 : σ.loc 46 = (vb n 9 : ℤ)) (h47 : σ.loc 47 = (vb n 10 : ℤ))
    (h48 : σ.loc 48 = (cb n K 2 : ℤ)) (h35 : σ.loc 35 = (upB n K : ℤ))
    (h26 : σ.loc 26 = (cellDepth C : ℤ))
    (hREJ : σ.mem (vb n 8 + g) = bit (Rejected S g))
    (hREP : ¬ Rejected S g → σ.mem (vb n 12 + g) = ((rep S g : ℕ) : ℤ))
    (hANC : ¬ Rejected S g → σ.mem (vb n 11 + g) = (anchor S g : ℤ))
    (hDEP : ∀ c, 1 ≤ c → c < K → σ.mem (cb n K 2 + c) = (cellDepth c : ℤ))
    (hUP : ∀ i, i ≤ 2 * S.b → σ.mem (upB n K + i) = ((C / 2 ^ i : ℕ) : ℤ))
    (hA : σ.mem (vb n 9 + g) = A S g) (hB : σ.mem (vb n 10 + g) = B S g)
    (h27 : σ.loc 27 = 2 * (S.b : ℤ) - 1)
    (h28 : σ.loc 28 = bit (IsLeaf n C))
    (h29 : σ.loc 29 = cellLo n C) (h30 : σ.loc 30 = cellHi n C)
    (hch : ¬ IsLeaf n C → σ.loc 31 = cellLo n (2 * C) ∧ σ.loc 32 = cellHi n (2 * C) ∧
      σ.loc 33 = cellLo n (2 * C + 1) ∧ σ.loc 34 = cellHi n (2 * C + 1)) :
    Ends lim P d flagL σ T (fun σ' => σ'.mem = σ.mem ∧ KeepV σ σ' ∧ FlagsOK S C g σ') := by
  have hgn := g.isLt
  have hgz : ((g : ℕ) : ℤ) < n := by exact_mod_cast hgn
  have e1 : ((vb n 12 + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have e4 : ((vb n 8 : ℕ) : ℤ) + n ≤ vb n 12 := by unfold vb; push_cast; nlinarith
  push_cast at e1
  unfold flagL
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp; omega) (by simp; omega) ?_
  refine Ends.setB (by simp [h43, h18, abs_le]; constructor <;> omega) (by simp; omega) ?_
  refine Ends.dh_ldB (vb n 8 + g) (by simp [h43, h18]) (by unfold vb at hsp ⊢; omega)
    (by simp; omega) ?_
  have hnone : ∀ (σ' : State) (T' : ℕ), σ'.mem = σ.mem → KeepV σ σ' →
      (∀ x, 12 ≤ x → x < 18 → σ'.loc x = 0) → g ∉ groups S →
      Ends lim P d .skip σ' T' (fun σ'' => σ''.mem = σ.mem ∧ KeepV σ σ'' ∧
      FlagsOK S C g σ'') := by
    intro σ' T' hm hk hf hc
    refine Ends.skip' ⟨hm, hk, flags_zero (fun j hj hm => hc
      (mem_xset hj hb hθ ⟨hC1, by omega⟩ hm).1) (hf 12 (by norm_num) (by norm_num))
      (hf 13 (by norm_num) (by norm_num)) (hf 14 (by norm_num) (by norm_num))
      (hf 15 (by norm_num) (by norm_num)) (hf 16 (by norm_num) (by norm_num))
      (hf 17 (by norm_num) (by norm_num))⟩
  refine Ends.iteL (by simp; omega) (by simp; omega) (fun h1 => ?_) (fun h1 => ?_)
  · simp only [Cond.Holds, Expr.val, dhV, dhC, State.setv_loc, Function.update_apply] at h1
    norm_num at h1
    rw [hREJ] at h1
    have hnr : ¬ Rejected S g := by intro hr; rw [bit_true hr] at h1; norm_num at h1
    refine Ends.setB (by simp [h44, h18, abs_le]; constructor <;> omega) (by simp; omega) ?_
    refine Ends.dh_ldB (vb n 12 + g) (by simp [h44, h18]) (by omega) (by simp; omega) ?_
    refine Ends.iteL (by simp) (by simp; omega) (fun h2 => ?_) (fun h2 => ?_)
    · simp only [Cond.Holds, Expr.val, dhV, State.setv_loc, Function.update_apply] at h2
      norm_num at h2
      rw [hREP hnr, h18] at h2
      have hg : g ∈ groups S := (groups_iff S g).2 ⟨hnr, Fin.ext (by exact_mod_cast h2)⟩
      refine Ends.mono (innerL_spec (T := 115) (by norm_num) hw hb hθ hK hC1 hCK hg hlo hlo' hspw
        hsp hsp2 hsp3 (by simp [h18]) (by simp [h45]) (by simp [h46]) (by simp [h47])
        (by simp [h48]) (by simp [h35]) (by simp [h26]) (by simp [hANC hnr])
        (fun c h1 h2 => by simp [hDEP c h1 h2]) (fun i hi => by simp [hUP i hi])
        (by simp [hA]) (by simp [hB]) (by simp [h27]) (by simp [h28]) (by simp [h29])
        (by simp [h30]) (fun hl => by obtain ⟨a, b, c, e⟩ := hch hl; simp [a, b, c, e])
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (by simp; omega) ?_
      rintro σ' ⟨hm, hke, hfl⟩
      refine ⟨by simp [hm], fun x hx hx' => ?_, hfl⟩
      rw [hke x hx hx']
      simp only [State.setv_loc, Function.update_apply]
      rw [if_neg (by omega), if_neg hx', if_neg (by omega), if_neg hx', if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    · refine hnone _ _ (by simp) (fun x hx hx' => ?_) (fun x hx hx' => ?_) (fun hc => ?_)
      · simp only [State.setv_loc, Function.update_apply]
        rw [if_neg (by omega), if_neg hx', if_neg (by omega), if_neg hx', if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      · simp only [State.setv_loc, Function.update_apply]
        interval_cases x <;> simp
      · simp only [Cond.Holds, Expr.val, dhV, State.setv_loc, Function.update_apply] at h2
        norm_num at h2
        rw [hREP hnr, h18] at h2
        exact h2 (by rw [((groups_iff S g).1 hc).2])
  · refine hnone _ _ (by simp) (fun x hx hx' => ?_) (fun x hx hx' => ?_) (fun hc => ?_)
    · simp only [State.setv_loc, Function.update_apply]
      rw [if_neg (by omega), if_neg hx', if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp only [State.setv_loc, Function.update_apply]
      interval_cases x <;> simp
    · simp only [Cond.Holds, Expr.val, dhV, dhC, State.setv_loc, Function.update_apply] at h1
      norm_num at h1
      rw [hREJ, bit_false (notRej_of_groups hc)] at h1
      exact h1 rfl

def Lst (X : Finset (Fin n)) (m : ℕ) : List (Fin n) :=
  ((List.finRange n).take m).filter (fun g => decide (g ∈ X))

theorem Lst_len (X : Finset (Fin n)) (m : ℕ) : (Lst X m).length ≤ m :=
  le_trans (List.length_filter_le _ _) (by simp)

theorem Lst_succ (X : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    Lst X (m + 1) = Lst X m ++ (if (⟨m, hm⟩ : Fin n) ∈ X then [⟨m, hm⟩] else []) := by
  unfold Lst
  rw [List.take_succ]
  have : (List.finRange n)[m]? = some ⟨m, hm⟩ := by simp [hm]
  rw [this]
  simp only [Option.toList_some, List.filter_append]
  split_ifs with h <;> simp [h]

theorem Lst_full (X : Finset (Fin n)) : Lst X n = X.sort (· ≤ ·) := by
  unfold Lst; rw [List.take_of_length_le (by simp)]; exact sort_filter X

def appL (f base cnt : ℕ) : Stmt :=
  .ite (.eq (dhV f) (dhC 1))
    (.seq (.set 36 (dhAdd (dhV base) (dhV cnt))) (.seq (.store (dhV 36) (dhV 18))
      (.set cnt (dhAdd (dhV cnt) (dhC 1)))))
    .skip

theorem appL_spec {lim : Limits} {P : Program} {d : ℕ} {σ : State} {f base cnt : ℕ}
    {Bs m : ℕ} {X : Finset (Fin n)} {T : ℕ} (hm : m < n) (hT : 15 ≤ T)
    (hfc : f ≠ 36 ∧ base ≠ 36 ∧ cnt ≠ 36 ∧ cnt ≠ 18 ∧ base ≠ cnt ∧ f ≠ cnt)
    (hspw : (lim.space : ℤ) ≤ lim.word) (hsp : Bs + n ≤ lim.space)
    (hf : σ.loc f = bit ((⟨m, hm⟩ : Fin n) ∈ X)) (hb : σ.loc base = (Bs : ℤ))
    (hc : σ.loc cnt = ((Lst X m).length : ℤ)) (h18 : σ.loc 18 = (m : ℤ))
    (hL : ArrL σ.mem Bs (Lst X m)) :
    Ends lim P d (appL f base cnt) σ T (fun σ' =>
      σ'.loc cnt = ((Lst X (m + 1)).length : ℤ) ∧ ArrL σ'.mem Bs (Lst X (m + 1)) ∧
      (∀ x, x ≠ 36 → x ≠ cnt → σ'.loc x = σ.loc x) ∧
      (∀ a, (a < Bs ∨ Bs + n ≤ a) → σ'.mem a = σ.mem a)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hfc
  have hlen := Lst_len X m
  have hspz : ((Bs + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hlz : ((Lst X m).length : ℤ) < n := by exact_mod_cast (by omega : (Lst X m).length < n)
  rw [Lst_succ X m hm]
  unfold appL
  refine Ends.iteL (by simp; omega) (by simp; omega) (fun h1 => ?_) (fun h1 => ?_)
  · simp only [Cond.Holds, Expr.val, dhV, dhC, hf] at h1
    have hX : (⟨m, hm⟩ : Fin n) ∈ X := by by_contra hc'; rw [bit_false hc'] at h1; norm_num at h1
    rw [if_pos hX]
    refine Ends.setB (by simp [hb, hc, abs_le]; constructor <;> omega) (by simp; omega) ?_
    refine Ends.storeB (by simp) (by simp) ?_ (by simp; omega) ?_
    · simp [Limits.Addr, hb, hc]; constructor <;> omega
    refine Ends.setL (by simp [Function.update_apply, n4, n3, hc, abs_le]; constructor <;> omega)
      (by simp; omega) ⟨?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, n4, n3, hc]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      have ht : (((Bs : ℤ) + ((Lst X m).length : ℤ))).toNat = Bs + (Lst X m).length := by omega
      simp [Function.update_apply, hb, hc, ht]
      by_cases hi' : i < (Lst X m).length
      · rw [if_neg (by omega), hL i hi', List.getElem_append_left hi']
      · have : i = (Lst X m).length := by omega
        subst this
        rw [if_pos rfl, List.getElem_append_right (le_refl _)]
        simp [h18]
    · intro x hx hx'
      simp [Function.update_apply, hx, hx']
    · intro a ha
      have ht : (((Bs : ℤ) + ((Lst X m).length : ℤ))).toNat = Bs + (Lst X m).length := by omega
      simp [Function.update_apply, hb, hc, ht]
      intro h; omega
  · simp only [Cond.Holds, Expr.val, dhV, dhC, hf] at h1
    have hX : (⟨m, hm⟩ : Fin n) ∉ X := by intro hc'; rw [bit_true hc'] at h1; exact h1 rfl
    rw [if_neg hX, List.append_nil]
    exact Ends.skip' ⟨hc, hL, fun _ _ _ => rfl, fun _ _ => rfl⟩

def LC (S : Setup n) (K b C : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 26 = (cellDepth C : ℤ) ∧ σ.loc 27 = 2 * (b : ℤ) - 1 ∧
  σ.loc 28 = bit (IsLeaf n C) ∧ σ.loc 29 = cellLo n C ∧ σ.loc 30 = cellHi n C ∧
  (¬ IsLeaf n C → σ.loc 31 = cellLo n (2 * C) ∧ σ.loc 32 = cellHi n (2 * C) ∧
      σ.loc 33 = cellLo n (2 * C + 1) ∧ σ.loc 34 = cellHi n (2 * C + 1)) ∧
  σ.loc 35 = (upB n K : ℤ) ∧
  (∀ j < 6, σ.loc (37 + j) = (vb n (18 + j) : ℤ)) ∧
  σ.loc 43 = (vb n 8 : ℤ) ∧ σ.loc 44 = (vb n 12 : ℤ) ∧ σ.loc 45 = (vb n 11 : ℤ) ∧
  σ.loc 46 = (vb n 9 : ℤ) ∧ σ.loc 47 = (vb n 10 : ℤ) ∧ σ.loc 48 = (cb n K 2 : ℤ)

theorem LC.keep {S : Setup n} {K b C : ℕ} {σ σ' : State} (h : LC S K b C σ)
    (hk : ∀ x, (x = 0 ∨ 26 ≤ x) → x ≠ 36 → σ'.loc x = σ.loc x) : LC S K b C σ' := by
  obtain ⟨h0, h26, h27, h28, h29, h30, hch, h35, hL, h43, h44, h45, h46, h47, h48⟩ := h
  refine ⟨by rw [hk 0 (by omega) (by omega), h0], by rw [hk 26 (by omega) (by omega), h26],
    by rw [hk 27 (by omega) (by omega), h27], by rw [hk 28 (by omega) (by omega), h28],
    by rw [hk 29 (by omega) (by omega), h29], by rw [hk 30 (by omega) (by omega), h30],
    fun hl => ?_, by rw [hk 35 (by omega) (by omega), h35], fun j hj => ?_,
    by rw [hk 43 (by omega) (by omega), h43], by rw [hk 44 (by omega) (by omega), h44],
    by rw [hk 45 (by omega) (by omega), h45], by rw [hk 46 (by omega) (by omega), h46],
    by rw [hk 47 (by omega) (by omega), h47], by rw [hk 48 (by omega) (by omega), h48]⟩
  · obtain ⟨a, b', c, e⟩ := hch hl
    exact ⟨by rw [hk 31 (by omega) (by omega), a], by rw [hk 32 (by omega) (by omega), b'],
      by rw [hk 33 (by omega) (by omega), c], by rw [hk 34 (by omega) (by omega), e]⟩
  · rw [hk (37 + j) (by omega) (by omega), hL j hj]

def UPmem (K b C : ℕ) (m : ℕ → ℤ) : Prop := ∀ i, i ≤ 2 * b → m (upB n K + i) = ((C / 2 ^ i : ℕ) : ℤ)

def LInv (S : Setup n) (K b C : ℕ) (mem0 : ℕ → ℤ) (s m : ℕ) (σ : State) : Prop :=
  LC S K b C σ ∧ σ.loc 18 = (m : ℤ) ∧
  (∀ j < 6, σ.loc (6 + j) = ((Lst (Xset S C j) (if j < s then m + 1 else m)).length : ℤ) ∧
    ArrL σ.mem (vb n (18 + j)) (Lst (Xset S C j) (if j < s then m + 1 else m))) ∧
  UPmem (n := n) K b C σ.mem ∧ Frame mem0 σ.mem [(vb n 18, 6 * n), (upB n K, 2 * b + 8)]

theorem vb_mono (n a c : ℕ) (h : a ≤ c) : vb n a ≤ vb n c := by
  unfold vb; have := Nat.mul_le_mul_right n h; omega

theorem vb_succ (n a : ℕ) : vb n (a + 1) = vb n a + n := by unfold vb; ring

theorem vb_disj {n a c i : ℕ} (h : a ≠ c) (hi : i < n) :
    vb n a + i < vb n c ∨ vb n c + n ≤ vb n a + i := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := vb_mono n (a + 1) c h; rw [vb_succ] at this; omega
  · right; have := vb_mono n (c + 1) a h; rw [vb_succ] at this; omega

set_option maxHeartbeats 1000000 in
theorem app_step {lim : Limits} {P : Program} {d K b C : ℕ} {S : Setup n} {mem0 : ℕ → ℤ}
    {σ : State} {s m T : ℕ} (hs : s < 6) (hm : m < n) (hT : 15 ≤ T)
    (hspw : (lim.space : ℤ) ≤ lim.word) (hsp : vb n 24 ≤ upB n K) (hsp' : upB n K ≤ lim.space)
    (hI : LInv S K b C mem0 s m σ)
    (hf : ∀ j, s ≤ j → j < 6 → σ.loc (12 + j) = bit ((⟨m, hm⟩ : Fin n) ∈ Xset S C j)) :
    Ends lim P d (appL (12 + s) (37 + s) (6 + s)) σ T (fun σ' => LInv S K b C mem0 (s + 1) m σ' ∧
      ∀ j, s + 1 ≤ j → j < 6 → σ'.loc (12 + j) = bit ((⟨m, hm⟩ : Fin n) ∈ Xset S C j)) := by
  obtain ⟨hLC, h18, hL, hUP, hFr⟩ := hI
  obtain ⟨hc, hA⟩ := hL s hs
  rw [if_neg (by omega)] at hc hA
  have hvs : vb n (18 + s) + n ≤ vb n 24 := by
    have := vb_mono n (18 + s + 1) 24 (by omega); rw [vb_succ] at this; omega
  refine Ends.mono (appL_spec (X := Xset S C s) (Bs := vb n (18 + s)) hm hT (by omega) hspw
    (by omega) (hf s le_rfl hs) (hLC.2.2.2.2.2.2.2.2.1 s hs) hc h18 hA) le_rfl ?_
  rintro σ' ⟨hc', hA', hloc, hmem⟩
  have hsame : ∀ a, (a < vb n 18 ∨ vb n 24 ≤ a) → σ'.mem a = σ.mem a := by
    intro a ha; apply hmem
    have := vb_mono n 18 (18 + s) (by omega)
    omega
  refine ⟨⟨hLC.keep (fun x hx hx' => hloc x hx' (by omega)), by rw [hloc 18 (by omega) (by omega), h18],
    fun j hj => ?_, fun i hi => ?_, fun a ha => ?_⟩, fun j hj hj' => ?_⟩
  · by_cases hjs : j = s
    · subst hjs; rw [if_pos (by omega)]; exact ⟨hc', hA'⟩
    · obtain ⟨cj, Aj⟩ := hL j hj
      have e : (if j < s + 1 then m + 1 else m) = (if j < s then m + 1 else m) := by
        split_ifs <;> omega
      rw [e]
      refine ⟨by rw [hloc (6 + j) (by omega) (by omega), cj], fun i hi => ?_⟩
      have hli := Lst_len (Xset S C j) (if j < s then m + 1 else m)
      have hi' : i < n := by
        have := lt_of_lt_of_le hi hli; split_ifs at this <;> omega
      rw [hmem _ (vb_disj (by omega : 18 + j ≠ 18 + s) hi'), Aj i hi]
  · rw [hsame _ (by right; unfold upB at *; omega), hUP i hi]
  · have h1 : ∀ w ∈ [(vb n 18, 6 * n), (upB n K, 2 * b + 8)], a < w.1 ∨ w.1 + w.2 ≤ a := ha
    have ha1 := h1 (vb n 18, 6 * n) (by simp)
    have h624 : vb n 18 + 6 * n = vb n 24 := by unfold vb; ring
    simp only at ha1
    rw [hsame a (by omega), hFr a ha]
  · rw [hloc (12 + j) (by omega) (by omega), hf j (by omega) hj']

def appsL : Stmt :=
  .seq (appL 12 37 6) (.seq (appL 13 38 7) (.seq (appL 14 39 8) (.seq (appL 15 40 9)
    (.seq (appL 16 41 10) (appL 17 42 11)))))

def vbody : Stmt := .seq flagL appsL

set_option maxHeartbeats 1000000 in
theorem apps_spec {lim : Limits} {P : Program} {d K b C : ℕ} {S : Setup n} {mem0 : ℕ → ℤ}
    {σ : State} {m : ℕ} (hm : m < n)
    (hspw : (lim.space : ℤ) ≤ lim.word) (hsp : vb n 24 ≤ upB n K) (hsp' : upB n K ≤ lim.space)
    (hI : LInv S K b C mem0 0 m σ)
    (hf : ∀ j, j < 6 → σ.loc (12 + j) = bit ((⟨m, hm⟩ : Fin n) ∈ Xset S C j)) :
    Ends lim P d appsL σ 90 (fun σ' => LInv S K b C mem0 6 m σ') := by
  unfold appsL
  refine Ends.dh_seqR (T₁ := 15) (T₂ := 75) _ (app_step (s := 0) (by norm_num) hm le_rfl hspw hsp hsp'
    hI (fun j _ hj => hf j hj)) (fun σ1 h1 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 15) (T₂ := 60) _ (app_step (s := 1) (by norm_num) hm le_rfl hspw hsp hsp'
    h1.1 h1.2) (fun σ2 h2 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 15) (T₂ := 45) _ (app_step (s := 2) (by norm_num) hm le_rfl hspw hsp hsp'
    h2.1 h2.2) (fun σ3 h3 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 15) (T₂ := 30) _ (app_step (s := 3) (by norm_num) hm le_rfl hspw hsp hsp'
    h3.1 h3.2) (fun σ4 h4 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 15) (T₂ := 15) _ (app_step (s := 4) (by norm_num) hm le_rfl hspw hsp hsp'
    h4.1 h4.2) (fun σ5 h5 => ?_) (by norm_num)
  exact Ends.mono (app_step (s := 5) (by norm_num) hm le_rfl hspw hsp hsp' h5.1 h5.2) le_rfl
    (fun _ h => h.1)

structure LEnv (lim : Limits) (S : Setup n) (K b C p q : ℕ) (mem0 : ℕ → ℤ) : Prop where
  hw : 1 ≤ lim.word
  hb : 4 ≤ S.b
  hSb : S.b = b
  hθ : S.θ < 2 * bigM n
  hK : K = 8 * bigM n
  hC1 : 1 ≤ C
  hCK : C < K
  hlo : cellLo n C < cellHi n C
  hlo' : ¬ IsLeaf n C → ∀ j < 2, cellLo n (2 * C + j) < cellHi n (2 * C + j)
  hspw : (lim.space : ℤ) ≤ lim.word
  hsp : 3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space
  hsm : StructMem mem0 n K S p q

set_option maxHeartbeats 1000000 in
theorem vstep {lim : Limits} {P : Program} {d K b C p q : ℕ} {S : Setup n} {mem0 : ℕ → ℤ}
    {σ : State} {m : ℕ} (hm : m < n) (E : LEnv lim S K b C p q mem0)
    (hI : LInv S K b C mem0 0 m σ) :
    Ends lim P d vbody σ 240 (fun σ' => σ'.loc 18 = m ∧
      LInv S K b C mem0 0 (m + 1) (σ'.setv 18 (m + 1))) := by
  have hI0 := hI
  obtain ⟨hLC, h18, hL, hUP, hFr⟩ := hI0
  obtain ⟨h0, h26, h27, h28, h29, h30, hch, h35, hLb, h43, h44, h45, h46, h47, h48⟩ := hLC
  have hsm := E.hsm
  have hSb := E.hSb
  have hspE := E.hsp
  have hCK := E.hCK
  set g : Fin n := ⟨m, hm⟩ with hgdef
  have hv24 : vb n 24 ≤ upB n K := by unfold vb upB; omega
  have hfr : ∀ a, a < vb n 18 ∨ (vb n 24 ≤ a ∧ a < upB n K) → σ.mem a = mem0 a := by
    intro a ha; apply hFr
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have h624 : vb n 18 + 6 * n = vb n 24 := by unfold vb; ring
    rcases hw with rfl | rfl <;> simp only <;> omega
  have hvj : ∀ j, j ≤ 12 → vb n j + m < vb n 18 := by
    intro j hj; have := vb_mono n (j + 1) 18 (by omega); rw [vb_succ] at this; omega
  refine Ends.dh_seqR (T₁ := 150) (T₂ := 90) _ (flagL_spec (g := g) (T := 150) le_rfl E.hw E.hb E.hθ
    E.hK E.hC1 E.hCK E.hlo E.hlo' E.hspw (by unfold vb; omega) (by unfold cb; omega)
    (by rw [hSb]; unfold upB; omega) h18 h43 h44 h45 h46 h47 h48 h35 h26
    (by rw [hfr _ (Or.inl (hvj 8 (by norm_num)))]; exact hsm.rej g)
    (fun hr => by rw [hfr _ (Or.inl (hvj 12 (by norm_num)))]; exact hsm.rep g hr)
    (fun hr => by rw [hfr _ (Or.inl (hvj 11 (by norm_num))), hsm.anc g]; simp only [if_neg hr])
    (fun c h1 h2 => by
      rw [hfr _ (Or.inr ⟨by unfold vb cb; omega, by unfold cb upB; omega⟩)]; exact hsm.cdep c h1 h2)
    (fun i hi => hUP i (by rw [← hSb]; exact hi))
    (by rw [hfr _ (Or.inl (hvj 9 (by norm_num)))]; exact hsm.aa g)
    (by rw [hfr _ (Or.inl (hvj 10 (by norm_num)))]; exact hsm.bb g)
    (by rw [h27, hSb]) h28 h29 h30 hch) (fun σ1 hR => ?_) (by norm_num)
  obtain ⟨hm1, hk1, hfl⟩ := hR
  have hI1 : LInv S K b C mem0 0 m σ1 := by
    refine ⟨LC.keep (σ := σ) ⟨h0, h26, h27, h28, h29, h30, hch, h35, hLb, h43, h44, h45, h46, h47, h48⟩
      (fun x hx hx' => hk1 x (by omega) hx'), by rw [hk1 18 (by omega) (by omega), h18],
      fun j hj => ?_, by rw [hm1]; exact hUP, by rw [hm1]; exact hFr⟩
    rw [hk1 (6 + j) (by omega) (by omega), hm1]; exact hL j hj
  refine Ends.mono (apps_spec hm E.hspw hv24 (by unfold upB; have := E.hsp; omega) hI1 ?_) le_rfl ?_
  · obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hfl
    intro j hj; interval_cases j
    · exact f0
    · exact f1
    · exact f2
    · exact f3
    · exact f4
    · exact f5
  · rintro σ' ⟨hLC', h18', hL', hUP', hFr'⟩
    refine ⟨h18', ⟨hLC'.keep (fun x hx hx' => by rw [setv_ne _ _ (by omega)]), by simp, fun j hj => ?_,
      hUP', hFr'⟩⟩
    rw [if_neg (by omega), setv_ne _ _ (by omega)]
    have := hL' j hj; rw [if_pos hj] at this; exact this

end F4

end IntervalMaxCutEPTAS.Impl

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme Light Classical

variable {n : ℕ}

namespace F4

theorem ldAdd_val (σ : State) {x y a c : ℕ} (hx : σ.loc x = a) (hy : σ.loc y = c) :
    (Expr.load (dhAdd (dhV x) (dhV y))).val σ = σ.mem (a + c) := by
  simp only [Expr.val, Op.eval, dhAdd, dhV, hx, hy]
  rw [← Nat.cast_add, Int.toNat_natCast]

theorem Ends.dh_ldAddB {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ}
    {Q : State → Prop} {x y z : ℕ} {s : Stmt} (a c : ℕ) {v : ℤ} (hx : σ.loc x = a)
    (hy : σ.loc y = c) (ha : a + c < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hT : 5 ≤ T)
    (hv : σ.mem (a + c) = v) (h : Ends lim P d s (σ.setv z v) (T - 5) Q) :
    Ends lim P d (.seq (.set z (.load (dhAdd (dhV x) (dhV y)))) s) σ T Q := by
  have ha' : ((a + c : ℕ) : ℤ) < lim.space := by exact_mod_cast ha
  push_cast at ha'
  refine Ends.setB ?_ (by simp only [Expr.cost, dhAdd, dhV]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, dhAdd, dhV, hx, hy, Limits.Addr, abs_le]
    refine ⟨⟨trivial, trivial, by omega, by omega⟩, by omega, ?_⟩
    exact_mod_cast ha
  · rw [ldAdd_val σ hx hy, hv]; exact h

def preL : Stmt :=
  .seq (.set 35 (dhAdd (dhAdd (dhC 3) (dhMul (dhC 29) (dhV 0))) (dhMul (dhC 8) (dhV 1)))) $
  .seq (.set 37 (dhAdd (dhC 3) (dhMul (dhC 20) (dhV 0)))) $
  .seq (.set 38 (dhAdd (dhC 3) (dhMul (dhC 21) (dhV 0)))) $
  .seq (.set 39 (dhAdd (dhC 3) (dhMul (dhC 22) (dhV 0)))) $
  .seq (.set 40 (dhAdd (dhC 3) (dhMul (dhC 23) (dhV 0)))) $
  .seq (.set 41 (dhAdd (dhC 3) (dhMul (dhC 24) (dhV 0)))) $
  .seq (.set 42 (dhAdd (dhC 3) (dhMul (dhC 25) (dhV 0)))) $
  .seq (.set 43 (dhAdd (dhC 3) (dhMul (dhC 10) (dhV 0)))) $
  .seq (.set 44 (dhAdd (dhC 3) (dhMul (dhC 14) (dhV 0)))) $
  .seq (.set 45 (dhAdd (dhC 3) (dhMul (dhC 13) (dhV 0)))) $
  .seq (.set 46 (dhAdd (dhC 3) (dhMul (dhC 11) (dhV 0)))) $
  .seq (.set 47 (dhAdd (dhC 3) (dhMul (dhC 12) (dhV 0)))) $
  .seq (.set 49 (dhAdd (dhC 3) (dhMul (dhC 29) (dhV 0)))) $
  .seq (.set 50 (dhAdd (dhV 49) (dhV 1))) $
  .seq (.set 48 (dhAdd (dhV 50) (dhV 1))) $
  .seq (.set 51 (dhAdd (dhV 48) (dhV 1))) $
  .seq (.set 52 (dhAdd (dhV 2) (dhV 2))) $
  .set 27 (dhSub (dhV 52) (dhC 1))

def PreL (K b C : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 5 = C ∧
  σ.loc 6 = 0 ∧ σ.loc 7 = 0 ∧ σ.loc 8 = 0 ∧ σ.loc 9 = 0 ∧ σ.loc 10 = 0 ∧ σ.loc 11 = 0 ∧
  σ.loc 27 = 2 * (b : ℤ) - 1 ∧ σ.loc 35 = (upB n K : ℤ) ∧
  σ.loc 37 = (vb n 18 : ℤ) ∧ σ.loc 38 = (vb n 19 : ℤ) ∧ σ.loc 39 = (vb n 20 : ℤ) ∧
  σ.loc 40 = (vb n 21 : ℤ) ∧ σ.loc 41 = (vb n 22 : ℤ) ∧ σ.loc 42 = (vb n 23 : ℤ) ∧
  σ.loc 43 = (vb n 8 : ℤ) ∧ σ.loc 44 = (vb n 12 : ℤ) ∧ σ.loc 45 = (vb n 11 : ℤ) ∧
  σ.loc 46 = (vb n 9 : ℤ) ∧ σ.loc 47 = (vb n 10 : ℤ) ∧ σ.loc 48 = (cb n K 2 : ℤ) ∧
  σ.loc 49 = (cb n K 0 : ℤ) ∧ σ.loc 50 = (cb n K 1 : ℤ) ∧ σ.loc 51 = (cb n K 3 : ℤ) ∧
  σ.loc 52 = 2 * (b : ℤ)

theorem PreL.keep {K b C : ℕ} {σ σ' : State} (h : PreL (n := n) K b C σ)
    (hk : ∀ x, (x ≤ 11 ∨ x = 27 ∨ x = 35 ∨ (37 ≤ x ∧ x ≤ 52)) → σ'.loc x = σ.loc x) :
    PreL (n := n) K b C σ' := by
  unfold PreL at *
  rw [hk 0 (by omega), hk 5 (by omega), hk 6 (by omega), hk 7 (by omega), hk 8 (by omega),
    hk 9 (by omega), hk 10 (by omega), hk 11 (by omega), hk 27 (by omega), hk 35 (by omega),
    hk 37 (by omega), hk 38 (by omega), hk 39 (by omega), hk 40 (by omega), hk 41 (by omega),
    hk 42 (by omega), hk 43 (by omega), hk 44 (by omega), hk 45 (by omega), hk 46 (by omega),
    hk 47 (by omega), hk 48 (by omega), hk 49 (by omega), hk 50 (by omega), hk 51 (by omega),
    hk 52 (by omega)]
  exact h

set_option maxHeartbeats 1000000 in
theorem preL_spec {lim : Limits} {P : Program} {d K b p q C : ℕ} {mem : ℕ → ℤ}
    (hsp : 3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space) (hspw : (lim.space : ℤ) + 1000 ≤ lim.word) :
    Ends lim P d preL ⟨frame (stdArgs n K b p q ++ [(C : ℤ)]), mem⟩ 108
      (fun σ => PreL (n := n) K b C σ ∧ σ.mem = mem) := by
  have hspz : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  unfold preL
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setB (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine Ends.setL (by simp [frame, stdArgs, abs_le] <;> (try constructorm* _ ∧ _) <;> omega) (by simp only [Expr.cost, dhAdd, dhMul, dhC, dhV, dhSub]; omega) ?_
  refine ⟨?_, by simp⟩
  simp only [PreL, State.setv_loc, Function.update_apply]
  simp [frame, stdArgs, vb, cb, upB]
  constructorm* _ ∧ _ <;> ring

def cbody : Stmt :=
  .seq (.set 54 (.load (dhAdd (dhV 35) (dhV 53))))
  (.seq (.ite (.lt (dhV 54) (dhC 1)) (.set 54 (dhC 0)) (.set 54 (.load (dhAdd (dhV 51) (dhV 54)))))
    (.store (dhAdd (dhAdd (dhV 35) (dhV 53)) (dhC 1)) (dhV 54)))

def chainMem (mem0 : ℕ → ℤ) (U C j : ℕ) : ℕ → ℤ :=
  fun a => if U ≤ a ∧ a ≤ U + j then ((C / 2 ^ (a - U) : ℕ) : ℤ) else mem0 a

theorem chainMem_zero (mem0 : ℕ → ℤ) (U C : ℕ) :
    Function.update mem0 U (C : ℤ) = chainMem mem0 U C 0 := by
  funext a
  simp only [Function.update_apply, chainMem]
  by_cases h : a = U
  · subst h; simp
  · rw [if_neg h, if_neg (by omega)]

theorem chainMem_succ (mem0 : ℕ → ℤ) (U C j : ℕ) :
    Function.update (chainMem mem0 U C j) (U + j + 1) ((C / 2 ^ (j + 1) : ℕ) : ℤ) =
      chainMem mem0 U C (j + 1) := by
  funext a
  simp only [Function.update_apply, chainMem]
  by_cases h : a = U + j + 1
  · subst h; rw [if_pos rfl, if_pos (by omega)]; congr 3; omega
  · rw [if_neg h]
    by_cases h2 : U ≤ a ∧ a ≤ U + j
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

def CI (K b C : ℕ) (mem0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  PreL (n := n) K b C σ ∧ σ.loc 53 = j ∧ σ.mem = chainMem mem0 (upB n K) C j

set_option maxHeartbeats 1000000 in
theorem cstep {lim : Limits} {P : Program} {d K b C : ℕ} {mem0 : ℕ → ℤ} {σ : State} {j : ℕ}
    (hj : j < 2 * b) (hCK : C < K)
    (hsp : 3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space) (hspw : (lim.space : ℤ) + 1000 ≤ lim.word)
    (hcpar : ArrC mem0 (cb n K 3) K (fun C => ((C / 2 : ℕ) : ℤ)))
    (hI : CI (n := n) K b C mem0 j σ) :
    Ends lim P d cbody σ 21
      (fun σ' => σ'.loc 53 = j ∧ CI (n := n) K b C mem0 (j + 1) (σ'.setv 53 (j + 1))) := by
  obtain ⟨hP, h53, hm⟩ := hI
  obtain ⟨-, -, -, -, -, -, -, -, -, h35, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h51, -⟩ := id hP
  have hU : upB n K = 3 + 29 * n + 8 * K := rfl
  have hcb : cb n K 3 = 3 + 29 * n + 3 * K := rfl
  have hspz : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hu : σ.mem (upB n K + j) = ((C / 2 ^ j : ℕ) : ℤ) := by
    rw [hm]; simp only [chainMem, Nat.add_sub_cancel_left]; rw [if_pos (by omega)]
  have fin : ∀ σ' : State, σ'.loc 35 = (upB n K : ℤ) → σ'.loc 53 = (j : ℤ) →
      σ'.loc 54 = ((C / 2 ^ (j + 1) : ℕ) : ℤ) → σ'.mem = σ.mem →
      (∀ x, x ≠ 54 → σ'.loc x = σ.loc x) → ∀ T', 7 ≤ T' →
      Ends lim P d (.store (dhAdd (dhAdd (dhV 35) (dhV 53)) (dhC 1)) (dhV 54)) σ' T'
        (fun σ' => σ'.loc 53 = j ∧ CI (n := n) K b C mem0 (j + 1) (σ'.setv 53 (j + 1))) := by
    intro σ' h35' h53' h54' hm' hk T' hT'
    have hav : (dhAdd (dhAdd (dhV 35) (dhV 53)) (dhC 1)).val σ' = ((upB n K + j + 1 : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, dhAdd, dhV, dhC, h35', h53']; push_cast; ring
    have hle : C / 2 ^ (j + 1) ≤ C := Nat.div_le_self _ _
    refine Ends.storeL ?_ ?_ ?_ (by simp only [Expr.cost, dhAdd, dhV, dhC]; omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, dhAdd, dhV, dhC, h35', h53', abs_le]
      refine ⟨⟨trivial, trivial, by omega, by omega⟩, by omega, by omega, by omega⟩
    · simp only [Expr.Safe, dhV]
    · rw [hav]; simp only [Limits.Addr]; constructor <;> omega
    · rw [hav, Int.toNat_natCast]
      refine ⟨by simp [h53'], hP.keep (fun x hx => ?_), by simp, ?_⟩
      · simp only [State.setv_loc, State.setm_loc, Function.update_apply]
        rw [if_neg (by omega), hk x (by omega)]
      · simp only [State.setv_mem, State.setm_mem, dhV, Expr.val, h54', hm', hm]
        exact chainMem_succ mem0 (upB n K) C j
  unfold cbody
  refine Ends.dh_ldAddB (upB n K) j h35 h53 (by omega) (by omega) (by norm_num) hu ?_
  refine Ends.iteB (by simp [Cond.Safe, Expr.Safe]; omega) (by simp [Cond.cost, Expr.cost]) ?_ ?_
  · intro hlt
    have hu0 : C / 2 ^ j = 0 := by
      have h' : (σ.setv 54 ((C / 2 ^ j : ℕ) : ℤ)).loc 54 < ((1 : ℕ) : ℤ) := hlt
      rw [setv_self] at h'
      have h'' : C / 2 ^ j < 1 := by exact_mod_cast h'
      exact Nat.lt_one_iff.mp h''
    refine Ends.setB (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
    refine fin _ (by simp [h35]) (by simp [h53]) ?_ (by simp) (fun x hx => by simp [hx]) _
      (by simp [Expr.cost, Cond.cost])
    simp only [State.setv_loc, Function.update_apply, if_pos rfl, Expr.val, dhC]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hu0]; simp
  · intro hge
    have hu1 : 1 ≤ C / 2 ^ j := by
      have h' : ¬ (σ.setv 54 ((C / 2 ^ j : ℕ) : ℤ)).loc 54 < ((1 : ℕ) : ℤ) := hge
      rw [setv_self] at h'; omega
    have hle : C / 2 ^ j ≤ C := Nat.div_le_self _ _
    refine Ends.dh_ldAddB (cb n K 3) (C / 2 ^ j) (by simp [h51]) (by simp) (by omega) (by omega)
      (by simp [Cond.cost, Expr.cost]) (v := ((C / 2 ^ (j + 1) : ℕ) : ℤ)) ?_ ?_
    · simp only [State.setv_mem]
      rw [hm]; simp only [chainMem]; rw [if_neg (by omega), hcpar _ hu1 (by omega)]
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    · refine fin _ (by simp [h35]) (by simp [h53]) (by simp) (by simp) (fun x hx => by simp [hx]) _
        (by simp [Expr.cost, Cond.cost])

def cellL : Stmt :=
  .seq (.set 26 (.load (dhAdd (dhV 48) (dhV 5)))) $
  .seq (.set 29 (.load (dhAdd (dhV 49) (dhV 5)))) $
  .seq (.set 36 (.load (dhAdd (dhV 50) (dhV 5)))) $
  .seq (.set 30 (dhAdd (dhV 29) (dhV 36))) $
  .ite (.eq (dhV 36) (dhC 1)) (.set 28 (dhC 1)) $
  .seq (.set 28 (dhC 0)) $
  .seq (.set 55 (dhAdd (dhV 5) (dhV 5))) $
  .seq (.set 31 (.load (dhAdd (dhV 49) (dhV 55)))) $
  .seq (.set 36 (.load (dhAdd (dhV 50) (dhV 55)))) $
  .seq (.set 32 (dhAdd (dhV 31) (dhV 36))) $
  .seq (.set 55 (dhAdd (dhV 55) (dhC 1))) $
  .seq (.set 33 (.load (dhAdd (dhV 49) (dhV 55)))) $
  .seq (.set 36 (.load (dhAdd (dhV 50) (dhV 55)))) $
  .set 34 (dhAdd (dhV 33) (dhV 36))

def CellOK (C : ℕ) (σ : State) : Prop :=
  σ.loc 26 = (cellDepth C : ℤ) ∧ σ.loc 28 = bit (IsLeaf n C) ∧ σ.loc 29 = cellLo n C ∧
  σ.loc 30 = cellHi n C ∧
  (¬ IsLeaf n C → σ.loc 31 = cellLo n (2 * C) ∧ σ.loc 32 = cellHi n (2 * C) ∧
      σ.loc 33 = cellLo n (2 * C + 1) ∧ σ.loc 34 = cellHi n (2 * C + 1))

set_option maxHeartbeats 1000000 in
theorem cellL_spec {lim : Limits} {P : Program} {d K b C : ℕ} {σ : State}
    (hK : K = 8 * bigM n) (hC1 : 1 ≤ C) (hCK : C < K)
    (hsp : 3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space) (hspw : (lim.space : ℤ) + 1000 ≤ lim.word)
    (hP : PreL (n := n) K b C σ)
    (hclo : ∀ c, 1 ≤ c → c < K → σ.mem (cb n K 0 + c) = cellLo n c)
    (hclen : ∀ c, 1 ≤ c → c < K → σ.mem (cb n K 1 + c) = (cellLen n c : ℤ))
    (hcdep : ∀ c, 1 ≤ c → c < K → σ.mem (cb n K 2 + c) = (cellDepth c : ℤ)) :
    Ends lim P d cellL σ 70
      (fun σ' => PreL (n := n) K b C σ' ∧ CellOK (n := n) C σ' ∧ σ'.mem = σ.mem) := by
  obtain ⟨-, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48, h49, h50, -, -⟩ := id hP
  have hcb : ∀ j, cb n K j = 3 + 29 * n + j * K := fun j => rfl
  have hspz : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hKz : (K : ℤ) = 8 * (bigM n : ℤ) := by exact_mod_cast hK
  have hlen := cellLen_pos n C hC1 (by omega)
  have hbd := cellLo_bd n C hC1
  have hhi : cellLo n C + (cellLen n C : ℤ) ≤ 2 * (bigM n : ℤ) := hbd.2
  unfold cellL
  refine Ends.dh_ldAddB (cb n K 2) C h48 h5 (by rw [hcb]; omega) (by omega) (by norm_num)
    (hcdep C hC1 hCK) ?_
  refine Ends.dh_ldAddB (cb n K 0) C (by simp [h49]) (by simp [h5]) (by rw [hcb]; omega)
    (by omega) (by norm_num) (by simp only [State.setv_mem]; exact hclo C hC1 hCK) ?_
  refine Ends.dh_ldAddB (cb n K 1) C (by simp [h50]) (by simp [h5]) (by rw [hcb]; omega)
    (by omega) (by norm_num) (by simp only [State.setv_mem]; exact hclen C hC1 hCK) ?_
  refine Ends.setB (by simp [Expr.Safe, abs_le]; constructor <;> omega) (by simp [Expr.cost]) ?_
  refine Ends.iteL (by simp [Cond.Safe, Expr.Safe]; omega) (by simp [Cond.cost, Expr.cost]) ?_ ?_
  · intro hl
    have hleaf : IsLeaf n C := by
      simp [Cond.Holds] at hl; exact hl
    refine Ends.setL (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
    refine ⟨hP.keep (fun x hx => ?_), ?_, by simp⟩
    · simp only [State.setv_loc, Function.update_apply]
      split_ifs <;> first | rfl | omega
    · refine ⟨by simp, by simp [bit_true hleaf], by simp, by simp [cellHi, Expr.val, Op.eval],
        fun hnl => absurd hleaf hnl⟩
  · intro hl
    have hnl : ¬ IsLeaf n C := by
      simp [Cond.Holds] at hl; exact hl
    have hl2 : 2 ≤ cellLen n C := by unfold IsLeaf at hnl; omega
    have hC4 := lt_4M_of_len n C hC1 hl2
    have hl0 := cellLen_pos n (2 * C) (by omega) (by omega)
    have hl1 := cellLen_pos n (2 * C + 1) (by omega) (by omega)
    have hb0 := cellLo_bd n (2 * C) (by omega)
    have hb1 := cellLo_bd n (2 * C + 1) (by omega)
    have hh0 : cellLo n (2 * C) + (cellLen n (2 * C) : ℤ) ≤ 2 * (bigM n : ℤ) := hb0.2
    have hh1 : cellLo n (2 * C + 1) + (cellLen n (2 * C + 1) : ℤ) ≤ 2 * (bigM n : ℤ) := hb1.2
    refine Ends.setB (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
    refine Ends.setB (by simp [Expr.Safe, abs_le, h5]; constructor <;> omega) (by simp [Expr.cost]) ?_
    refine Ends.dh_ldAddB (cb n K 0) (2 * C) (by simp [h49]) (by simp [h5]; ring) (by rw [hcb]; omega)
      (by omega) (by simp [Expr.cost, Cond.cost])
      (by simp only [State.setv_mem]; exact hclo (2 * C) (by omega) (by omega)) ?_
    refine Ends.dh_ldAddB (cb n K 1) (2 * C) (by simp [h50]) (by simp [h5]; ring) (by rw [hcb]; omega)
      (by omega) (by simp [Expr.cost, Cond.cost])
      (by simp only [State.setv_mem]; exact hclen (2 * C) (by omega) (by omega)) ?_
    refine Ends.setB (by simp [Expr.Safe, abs_le]; constructor <;> omega) (by simp [Expr.cost, Cond.cost]) ?_
    refine Ends.setB (by simp [Expr.Safe, abs_le, h5]; constructorm* _ ∧ _ <;> omega)
      (by simp [Expr.cost, Cond.cost]) ?_
    refine Ends.dh_ldAddB (cb n K 0) (2 * C + 1) (by simp [h49]) (by simp [h5]; ring)
      (by rw [hcb]; omega) (by omega) (by simp [Expr.cost, Cond.cost])
      (by simp only [State.setv_mem]; exact hclo (2 * C + 1) (by omega) (by omega)) ?_
    refine Ends.dh_ldAddB (cb n K 1) (2 * C + 1) (by simp [h50]) (by simp [h5]; ring)
      (by rw [hcb]; omega) (by omega) (by simp [Expr.cost, Cond.cost])
      (by simp only [State.setv_mem]; exact hclen (2 * C + 1) (by omega) (by omega)) ?_
    refine Ends.setL (by simp [Expr.Safe, abs_le]; constructor <;> omega) (by simp [Expr.cost, Cond.cost]) ?_
    refine ⟨hP.keep (fun x hx => ?_), ?_, by simp⟩
    · simp only [State.setv_loc, Function.update_apply]
      split_ifs <;> first | rfl | omega
    · refine ⟨by simp, by simp [bit_false hnl], by simp, by simp [cellHi, Expr.val, Op.eval],
        fun _ => ⟨by simp, by simp [cellHi, Expr.val, Op.eval], by simp, by simp [cellHi, Expr.val, Op.eval]⟩⟩

def stL (j : ℕ) : Stmt := .store (dhAdd (dhAdd (dhV 35) (dhV 27)) (dhC (3 + j))) (dhV (6 + j))

def postL : Stmt := .seq (stL 0) (.seq (stL 1) (.seq (stL 2) (.seq (stL 3) (.seq (stL 4) (stL 5)))))

def PostI (L : ℕ) (σ0 : State) (j : ℕ) (σ : State) : Prop :=
  σ.loc = σ0.loc ∧ (∀ i < j, σ.mem (L + i) = σ0.loc (6 + i)) ∧
    ∀ a, (a < L ∨ L + j ≤ a) → σ.mem a = σ0.mem a

set_option maxHeartbeats 1000000 in
theorem st_step {lim : Limits} {P : Program} {d K b : ℕ} {σ0 σ : State} {j : ℕ} (hj : j < 6)
    (hb : 1 ≤ b) (hsp : upB n K + 2 * b + 8 ≤ lim.space) (hspw : (lim.space : ℤ) + 1000 ≤ lim.word)
    (h35 : σ0.loc 35 = (upB n K : ℤ)) (h27 : σ0.loc 27 = 2 * (b : ℤ) - 1)
    (hcnt : |σ0.loc (6 + j)| ≤ lim.word) (hI : PostI (lensB n K b) σ0 j σ) :
    Ends lim P d (stL j) σ 7 (PostI (lensB n K b) σ0 (j + 1)) := by
  obtain ⟨hl, hm, hf⟩ := hI
  have hspz : ((upB n K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hL : lensB n K b = upB n K + 2 * b + 2 := rfl
  have h35' : σ.loc 35 = (upB n K : ℤ) := by rw [hl]; exact h35
  have h27' : σ.loc 27 = 2 * (b : ℤ) - 1 := by rw [hl]; exact h27
  have hav : (dhAdd (dhAdd (dhV 35) (dhV 27)) (dhC (3 + j))).val σ = ((lensB n K b + j : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, dhAdd, dhV, dhC, h35', h27', hL]; push_cast; ring
  unfold stL
  refine Ends.storeL ?_ (by simp [Expr.Safe]) ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, dhAdd, dhV, dhC, h35', h27', abs_le]
    push_cast
    refine ⟨⟨trivial, trivial, by omega, by omega⟩, by omega, by omega, by omega⟩
  · rw [hav]; simp only [Limits.Addr]; constructor <;> omega
  · rw [hav, Int.toNat_natCast]
    refine ⟨by simp [hl], fun i hi => ?_, fun a ha => ?_⟩
    · simp only [State.setm_mem, Function.update_apply]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl]; simp [Expr.val, hl]
      · rw [if_neg (by omega)]; exact hm i (by omega)
    · simp only [State.setm_mem, Function.update_apply]
      rw [if_neg (by omega)]; exact hf a (by omega)

theorem postL_spec {lim : Limits} {P : Program} {d K b : ℕ} {σ0 : State}
    (hb : 1 ≤ b) (hsp : upB n K + 2 * b + 8 ≤ lim.space) (hspw : (lim.space : ℤ) + 1000 ≤ lim.word)
    (h35 : σ0.loc 35 = (upB n K : ℤ)) (h27 : σ0.loc 27 = 2 * (b : ℤ) - 1)
    (hcnt : ∀ j < 6, |σ0.loc (6 + j)| ≤ lim.word) :
    Ends lim P d postL σ0 42 (PostI (lensB n K b) σ0 6) := by
  have h0 : PostI (lensB n K b) σ0 0 σ0 := ⟨rfl, fun i hi => absurd hi (by omega), fun _ _ => rfl⟩
  unfold postL
  refine Ends.dh_seqR (T₁ := 7) (T₂ := 35) _ (st_step (j := 0) (by norm_num) hb hsp hspw h35 h27
    (hcnt 0 (by norm_num)) h0) (fun σ1 h1 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 7) (T₂ := 28) _ (st_step (j := 1) (by norm_num) hb hsp hspw h35 h27
    (hcnt 1 (by norm_num)) h1) (fun σ2 h2 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 7) (T₂ := 21) _ (st_step (j := 2) (by norm_num) hb hsp hspw h35 h27
    (hcnt 2 (by norm_num)) h2) (fun σ3 h3 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 7) (T₂ := 14) _ (st_step (j := 3) (by norm_num) hb hsp hspw h35 h27
    (hcnt 3 (by norm_num)) h3) (fun σ4 h4 => ?_) (by norm_num)
  refine Ends.dh_seqR (T₁ := 7) (T₂ := 7) _ (st_step (j := 4) (by norm_num) hb hsp hspw h35 h27
    (hcnt 4 (by norm_num)) h4) (fun σ5 h5 => ?_) (by norm_num)
  exact st_step (j := 5) (by norm_num) hb hsp hspw h35 h27 (hcnt 5 (by norm_num)) h5

theorem lc_of {S : Setup n} {K b C : ℕ} {σ : State} (hP : PreL (n := n) K b C σ)
    (hc : CellOK (n := n) C σ) : LC S K b C σ := by
  obtain ⟨h0, -, -, -, -, -, -, -, h27, h35, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47,
    h48, -, -, -, -⟩ := hP
  obtain ⟨h26, h28, h29, h30, hch⟩ := hc
  refine ⟨h0, h26, h27, h28, h29, h30, hch, h35, fun j hj => ?_, h43, h44, h45, h46, h47, h48⟩
  interval_cases j <;> assumption

end F4

open F4

def bodyLists : Stmt :=
  .seq preL (.seq (.store (dhV 35) (dhV 5)) (.seq (forL 53 (dhC 0) (dhV 52) cbody)
    (.seq cellL (.seq (forL 18 (dhC 0) (dhV 0) vbody) postL))))

set_option maxHeartbeats 1000000 in
theorem specListsG (P : Program) (hP : P[iLists]? = some bodyLists) : SpecListsG P := by
  refine ⟨bodyLists, hP, ?_⟩
  intro lim d d0 n K b p q S mem C hok hSb hθ hsm hC1 hCK
  have hsp := hok.dh_space_ge
  obtain ⟨hspw, hw0, hwn⟩ := hok.dh_word_nonneg
  have hwb := hok.dh_wbig
  have hw1000 : (lim.space : ℤ) + 1000 ≤ lim.word := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  have hK := hok.hK
  have hb := hok.hb
  have hspz : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hU : upB n K = 3 + 29 * n + 8 * K := rfl
  have h24 : vb n 24 ≤ upB n K := by unfold vb upB; omega
  have hLB : lensB n K b = upB n K + 2 * b + 2 := rfl
  unfold bodyLists
  refine Ends.dh_seqR (T₁ := 108) (T₂ := 500 * (n + b + 1) - 108) _
    (preL_spec (p := p) (q := q) hsp hw1000) (fun σ1 h1 => ?_) (by omega)
  obtain ⟨hP1, hm1⟩ := h1
  obtain ⟨h0, h5, -, -, -, -, -, -, -, h35, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h52⟩ := id hP1
  have hst : ((dhV 35).val σ1).toNat = upB n K := by simp [h35]
  refine Ends.storeB (by simp [Expr.Safe]) (by simp [Expr.Safe]) (by simp [Limits.Addr, h35]; omega)
    (by simp only [Expr.cost, dhV]; omega) ?_
  rw [hst]
  refine Ends.forB (x := 53) 0 (2 * b) 21 (fun j σ => CI (n := n) K b C mem j σ)
    (by simp [Expr.Safe]; omega) (by simp) (Nat.zero_le _) (by push_cast; omega) ?_ ?_
    (fun j σ _ hj hI => cstep hj hCK hsp hw1000 hsm.cpar hI) ?_ ?_
  · refine ⟨hP1.keep (fun x hx => ?_), by simp, ?_⟩
    · simp only [State.setv_loc, State.setm_loc, Function.update_apply]; rw [if_neg (by omega)]
    · simp only [State.setv_mem, State.setm_mem, Expr.val, dhV, h5, hm1]
      exact chainMem_zero mem (upB n K) C
  · rintro j σ - hj ⟨hPj, h53j, -⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h52j⟩ := hPj
    exact ⟨h53j, trivial, by simp [h52j]⟩
  · simp only [Expr.cost, forOv, dhC, dhV, Nat.sub_zero]; omega
  · intro σ2 hI2
    obtain ⟨hP2, -, hm2⟩ := hI2
    have hfar : ∀ a, a < upB n K → σ2.mem a = mem a := by
      intro a ha; rw [hm2]; simp only [chainMem]; rw [if_neg (by omega)]
    refine Ends.dh_seqR (T₁ := 70) (T₂ := 248 * n + 48) _ (cellL_spec hK hC1 hCK hsp hw1000 hP2
      (fun c h1 h2 => by rw [hfar _ (by unfold cb upB; omega)]; exact hsm.clo c h1 h2)
      (fun c h1 h2 => by rw [hfar _ (by unfold cb upB; omega)]; exact hsm.clen c h1 h2)
      (fun c h1 h2 => by rw [hfar _ (by unfold cb upB; omega)]; exact hsm.cdep c h1 h2))
      (fun σ3 h3 => ?_) (by simp only [Expr.cost, forOv, dhC, dhV, Nat.sub_zero]; omega)
    obtain ⟨hP3, hC3, hm3⟩ := h3
    obtain ⟨-, -, h6, h7, h8, h9, h10, h11, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      id hP3
    have hlen := cellLen_pos n C hC1 (by omega)
    have E : LEnv lim S K b C p q mem := by
      refine ⟨by omega, by rw [hSb]; exact hb, hSb, hθ, hK, hC1, hCK, ?_, ?_, hspw, hsp, hsm⟩
      · show cellLo n C < cellLo n C + cellLen n C; omega
      · intro hnl j hj
        have hl2 : 2 ≤ cellLen n C := by unfold IsLeaf at hnl; omega
        have hC4 := lt_4M_of_len n C hC1 hl2
        have := cellLen_pos n (2 * C + j) (by omega) (by omega)
        show cellLo n (2 * C + j) < cellLo n (2 * C + j) + cellLen n (2 * C + j); omega
    have hLst0 : ∀ X : Finset (Fin n), Lst X 0 = [] := by intro X; simp [Lst]
    refine Ends.forB (x := 18) 0 n 240 (fun m σ => LInv S K b C mem 0 m σ)
      (by simp [Expr.Safe]; omega) (by simp) (Nat.zero_le _) (by omega) ?_ ?_
      (fun j σ _ hj hI => vstep hj E hI)
      (by simp only [Expr.cost, forOv, dhC, dhV, Nat.sub_zero]; omega) ?_
    · refine ⟨(lc_of (S := S) hP3 hC3).keep (fun x hx hx' => by rw [setv_ne _ _ (by omega)]),
        by simp, fun j hj => ?_, ?_, ?_⟩
      · rw [if_neg (by omega), hLst0]
        refine ⟨?_, fun i h => by simp at h⟩
        rw [setv_ne _ _ (by omega)]
        simp only [List.length_nil, Nat.cast_zero]
        interval_cases j <;> assumption
      · intro i hi
        simp only [State.setv_mem, hm3, hm2, chainMem]
        rw [if_pos (by omega), Nat.add_sub_cancel_left]
      · intro a ha
        simp only [State.setv_mem, hm3, hm2, chainMem]
        have h2 := ha (upB n K, 2 * b + 8) (by simp)
        simp only at h2
        rw [if_neg (by omega)]
    · rintro j σ - hj ⟨hLC, h18, -⟩
      exact ⟨h18, trivial, by simp [hLC.1]⟩
    · intro σ4 hI4
      obtain ⟨hLC4, -, hL4, -, hFr4⟩ := hI4
      have h35_4 : σ4.loc 35 = (upB n K : ℤ) := hLC4.2.2.2.2.2.2.2.1
      have h27_4 : σ4.loc 27 = 2 * (b : ℤ) - 1 := hLC4.2.2.1
      have hlenX : ∀ j, ((Xset S C j).sort (· ≤ ·)).length ≤ n := by
        intro j; rw [Finset.length_sort]; exact (Finset.card_le_univ _).trans (by simp)
      have hcntv : ∀ j < 6, σ4.loc (6 + j) = (((Xset S C j).sort (· ≤ ·)).length : ℤ) ∧
          ArrL σ4.mem (vb n (18 + j)) ((Xset S C j).sort (· ≤ ·)) := by
        intro j hj; have := hL4 j hj; rw [if_neg (by omega), Lst_full] at this; exact this
      refine Ends.mono (postL_spec (by omega) (by unfold upB; omega) hw1000 h35_4 h27_4
        (fun j hj => ?_)) (by simp only [Expr.cost, forOv, dhC, dhV, Nat.sub_zero]; omega)
        (fun σ' hσ' => ?_)
      · rw [(hcntv j hj).1, abs_le]
        have := hlenX j
        have hz : (((Xset S C j).sort (· ≤ ·)).length : ℤ) ≤ n := by exact_mod_cast this
        constructor <;> omega
      · obtain ⟨-, hm', hf'⟩ := hσ'
        have hvb : ∀ j < 6, ∀ i < n, vb n (18 + j) + i < lensB n K b := by
          intro j hj i hi
          have := vb_mono n (18 + j + 1) 24 (by omega); rw [vb_succ] at this; omega
        have key : ∀ j < 6, ArrL σ'.mem (vb n (18 + j)) ((Xset S C j).sort (· ≤ ·)) ∧
            σ'.mem (lensB n K b + j) = (((Xset S C j).sort (· ≤ ·)).length : ℤ) := by
          intro j hj
          refine ⟨fun i hi => ?_, ?_⟩
          · have hin : i < n := lt_of_lt_of_le hi (hlenX j)
            rw [hf' _ (Or.inl (hvb j hj i hin))]; exact (hcntv j hj).2 i hi
          · rw [hm' j hj]; exact (hcntv j hj).1
        have k0 := key 0 (by norm_num)
        have k1 := key 1 (by norm_num)
        refine ⟨k0.1, k1.1, k0.2, k1.2, fun hnl => ?_, ?_⟩
        · obtain ⟨x2, x3, x4, x5⟩ := xset_nl (S := S) hnl
          have k2 := key 2 (by norm_num)
          have k3 := key 3 (by norm_num)
          have k4 := key 4 (by norm_num)
          have k5 := key 5 (by norm_num)
          rw [x2] at k2; rw [x3] at k3; rw [x4] at k4; rw [x5] at k5
          exact ⟨k2.1, k3.1, k4.1, k5.1, k2.2, k3.2, k4.2, k5.2⟩
        · intro a ha
          have h2 := ha (upB n K, 2 * b + 8) (by simp)
          simp only at h2
          rw [hf' a (by omega), hFr4 a ha]

theorem specLists (P : Program) (hP : P[iLists]? = some bodyLists) : SpecLists P :=
  (specListsG P hP).spec

end IntervalMaxCutEPTAS.Impl
end


