-- Prove2me | Definitions.hex_e1.hex_70.Def_IMCEPTAS_DpB
-- name    : IMCEPTAS_DpB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:31:48.071682+00:00
-- url     : https://prove2.me/theorems/e1706e95-a78b-46a9-b2d1-4f3379d58ae5
-- title:
--   EPTAS for interval Max-Cut: dynamic program II (child combination, y-enumeration)
-- statement:
--   The dynamic program of Section 5 of the source for the program of Theorem 1.1, part 2: the procedure that combines the two child tables at an internal cell (the bottom of the enumeration), and the recursive enumeration of the own-group counts $y$ of a cell, with correctness and cost proofs.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_2f.hex_74.Def_IMCEPTAS_DpA

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem wordOk_of_ok {lim : Limits} {n K b p q d : ℕ} (h : Ok lim n K b p q d) : WordOk lim n := by
  have h1 := h.hword; push_cast at h1
  have : ((n : ℤ) + 1) ^ 4 ≤ ((n : ℤ) + q + 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg q : (0 : ℤ) ≤ q)]) 4
  have : (0 : ℤ) ≤ lim.space := by positivity
  unfold WordOk; nlinarith

theorem StructMem.mono {m m' : ℕ → ℤ} {K : ℕ} {S : Setup n} {p q : ℕ}
    (h : StructMem m n K S p q)
    (hm : ∀ a, (a < vb n 16 ∨ (vb n 24 ≤ a ∧ a < cb n K 6)) → m' a = m a) :
    StructMem m' n K S p q := by
  have hv : ∀ j, j < 16 → ∀ v : Fin n, m' (vb n j + v) = m (vb n j + v) := fun j hj v => by
    apply hm; left
    have := v.isLt
    have : j * n ≤ 15 * n := Nat.mul_le_mul_right _ (by omega)
    unfold vb; omega
  have hc : ∀ j, j < 6 → ∀ C, 1 ≤ C → C < K → m' (cb n K j + C) = m (cb n K j + C) :=
    fun j hj C _ h2 => by
      apply hm; right
      have : j * K ≤ 5 * K := Nat.mul_le_mul_right _ (by omega)
      unfold cb vb; constructor <;> omega
  exact
    { rl := fun v => (hv 0 (by norm_num) v).trans (h.rl v)
      rr := fun v => (hv 1 (by norm_num) v).trans (h.rr v)
      deg := fun v => (hv 2 (by norm_num) v).trans (h.deg v)
      len := fun v => (hv 3 (by norm_num) v).trans (h.len v)
      sc := fun v => (hv 4 (by norm_num) v).trans (h.sc v)
      hd := fun v => (hv 5 (by norm_num) v).trans (h.hd v)
      hu := fun v => (hv 6 (by norm_num) v).trans (h.hu v)
      rej := fun v => (hv 8 (by norm_num) v).trans (h.rej v)
      aa := fun v => (hv 9 (by norm_num) v).trans (h.aa v)
      bb := fun v => (hv 10 (by norm_num) v).trans (h.bb v)
      anc := fun v => (hv 11 (by norm_num) v).trans (h.anc v)
      rep := fun v hv' => (hv 12 (by norm_num) v).trans (h.rep v hv')
      gsz := fun v hv' => (hv 13 (by norm_num) v).trans (h.gsz v hv')
      dlt := fun v hv' => (hv 14 (by norm_num) v).trans (h.dlt v hv')
      crd := fun v hv' => (hv 15 (by norm_num) v).trans (h.crd v hv')
      clo := fun C h1 h2 => (hc 0 (by norm_num) C h1 h2).trans (h.clo C h1 h2)
      clen := fun C h1 h2 => (hc 1 (by norm_num) C h1 h2).trans (h.clen C h1 h2)
      cdep := fun C h1 h2 => (hc 2 (by norm_num) C h1 h2).trans (h.cdep C h1 h2)
      cpar := fun C h1 h2 => (hc 3 (by norm_num) C h1 h2).trans (h.cpar C h1 h2)
      wc := fun C h1 h2 => (hc 5 (by norm_num) C h1 h2).trans (h.wc C h1 h2) }

theorem ArrL.mono {m m' : ℕ → ℤ} {base : ℕ} {L : List (Fin n)} (h : ArrL m base L)
    (hm : ∀ i < L.length, m' (base + i) = m (base + i)) : ArrL m' base L :=
  fun i hi => (hm i hi).trans (h i hi)

def TabOk (m : ℕ → ℤ) (n K b : ℕ) (S : Setup n) (γ : ℝ) (C' top : ℕ) : Prop :=
  0 ≤ m (cb n K 6 + C') ∧ tbl0 n K b ≤ (m (cb n K 6 + C')).toNat ∧
  (m (cb n K 6 + C')).toNat + nRows S γ C' * (W S C' + 1) ≤ top ∧
  ∀ x : Fin n → ℕ, IsBoundary S γ C' x → ∀ t ≤ W S C',
    m ((m (cb n K 6 + C')).toNat + tidx S γ C' x * (W S C' + 1) + t) = enc (F S γ C' x t)

theorem tidx_lt (S : Setup n) (γ : ℝ) (C : ℕ) (x : Fin n → ℕ) (hx : IsBoundary S γ C x) :
    tidx S γ C x < nRows S γ C :=
  idxOf_lt' S γ x _ (fun g hg => hx g ((mem_sort' _ _).1 hg))

theorem TabOk.mono {m m' : ℕ → ℤ} {K b : ℕ} {S : Setup n} {γ : ℝ} {C' top : ℕ}
    (h : TabOk m n K b S γ C' top) (hcb : m' (cb n K 6 + C') = m (cb n K 6 + C'))
    (hm : ∀ a, tbl0 n K b ≤ a → a < top → m' a = m a) : TabOk m' n K b S γ C' top := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [TabOk, hcb]
  refine ⟨h1, h2, h3, fun x hx t ht => ?_⟩
  have := tidx_lt S γ C' x hx
  have : tidx S γ C' x * (W S C' + 1) + t < nRows S γ C' * (W S C' + 1) := by
    have : (tidx S γ C' x + 1) * (W S C' + 1) ≤ nRows S γ C' * (W S C' + 1) :=
      Nat.mul_le_mul_right _ this
    nlinarith
  rw [hm _ (by omega) (by omega)]
  exact h4 x hx t ht

structure CellEnv (m : ℕ → ℤ) (n K b : ℕ) (S : Setup n) (p q C top : ℕ) : Prop where
  sm : StructMem m n K S p q
  lown : ArrL m (vb n 18) (ownList S C)
  lrec : ArrL m (vb n 19) (recList S C)
  len0 : m (lensB n K b) = (ownList S C).length
  len1 : m (lensB n K b + 1) = (recList S C).length
  ch : ¬ IsLeaf n C →
    ArrL m (vb n 20) (recList S (2 * C)) ∧ ArrL m (vb n 21) (recList S (2 * C + 1)) ∧
    ArrL m (vb n 22) (onList S C (2 * C)) ∧ ArrL m (vb n 23) (onList S C (2 * C + 1)) ∧
    m (lensB n K b + 2) = (recList S (2 * C)).length ∧
    m (lensB n K b + 3) = (recList S (2 * C + 1)).length ∧
    m (lensB n K b + 4) = (onList S C (2 * C)).length ∧
    m (lensB n K b + 5) = (onList S C (2 * C + 1)).length
  tab : ¬ IsLeaf n C → TabOk m n K b S (gam p q) (2 * C) top ∧
    TabOk m n K b S (gam p q) (2 * C + 1) top

theorem len_le_n (s : Finset (Fin n)) : (s.sort (· ≤ ·)).length ≤ n := by
  rw [length_sort']; exact card_le_n s

theorem CellEnv.mono {m m' : ℕ → ℤ} {K b : ℕ} {S : Setup n} {p q C top : ℕ}
    (h : CellEnv m n K b S p q C top) (hK : K = 8 * bigM n) (hC : 1 ≤ C) (hCK : C < K)
    (htop : tbl0 n K b ≤ top)
    (hm : ∀ a, (a < vb n 16 ∨ (vb n 18 ≤ a ∧ a < top)) → m' a = m a) :
    CellEnv m' n K b S p q C top := by
  have hT : tbl0 n K b = 3 + 29 * n + 8 * K + 2 * b + 8 := by unfold tbl0 upB; ring
  have hL : ∀ j, 18 ≤ j → j < 24 → ∀ (s : Finset (Fin n)) (L : List (Fin n)),
      L = s.sort (· ≤ ·) → ∀ i < L.length, m' (vb n j + i) = m (vb n j + i) := by
    intro j hj1 hj2 s L hLs i hi
    have := len_le_n s; rw [← hLs] at this
    apply hm; right
    have : j * n ≤ 23 * n := Nat.mul_le_mul_right _ (by omega)
    have : 18 * n ≤ j * n := Nat.mul_le_mul_right _ (by omega)
    unfold vb; constructor <;> omega
  have hlens : ∀ j, j < 6 → m' (lensB n K b + j) = m (lensB n K b + j) := fun j hj => by
    apply hm; right; unfold lensB upB vb; constructor <;> omega
  have hcbC : ∀ C', C' < K → m' (cb n K 6 + C') = m (cb n K 6 + C') := fun C' hC' => by
    apply hm; right; unfold cb vb; constructor <;> omega
  have htb : ∀ a, tbl0 n K b ≤ a → a < top → m' a = m a := fun a h1 h2 => by
    apply hm; right; unfold vb; constructor <;> omega
  have hl0 : m' (lensB n K b) = m (lensB n K b) := by simpa using hlens 0 (by norm_num)
  refine ⟨StructMem.mono h.sm (fun a ha => hm a ?_),
    ArrL.mono h.lown (hL 18 le_rfl (by norm_num) _ _ rfl),
    ArrL.mono h.lrec (hL 19 (by norm_num) (by norm_num) _ _ rfl),
    by rw [hl0, h.len0], by rw [hlens 1 (by norm_num), h.len1], fun hl => ?_, fun hl => ?_⟩
  · rcases ha with ha | ha
    · exact Or.inl ha
    · right; unfold cb vb at *; constructor <;> omega
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h.ch hl
    exact ⟨ArrL.mono c1 (hL 20 (by norm_num) (by norm_num) _ _ rfl),
      ArrL.mono c2 (hL 21 (by norm_num) (by norm_num) _ _ rfl),
      ArrL.mono c3 (hL 22 (by norm_num) (by norm_num) _ _ rfl),
      ArrL.mono c4 (hL 23 (by norm_num) (by norm_num) _ _ rfl),
      by rw [hlens 2 (by norm_num), c5], by rw [hlens 3 (by norm_num), c6],
      by rw [hlens 4 (by norm_num), c7], by rw [hlens 5 (by norm_num), c8]⟩
  · have h2C := child_lt n C hC (by omega) hl
    obtain ⟨t1, t2⟩ := h.tab hl
    exact ⟨TabOk.mono t1 (hcbC _ (by omega)) htb, TabOk.mono t2 (hcbC _ (by omega)) htb⟩

def vbE (j : ℕ) : Expr := .op .add (.const 3) (.op .mul (.const (2 + j)) (.var 0))

def cbE (j : ℕ) (e : Expr) : Expr :=
  .op .add (.op .add (.op .add (.const 3) (.op .mul (.const 29) (.var 0))) (.op .mul (.const j) (.var 1))) e

def lensE (j : ℕ) : Expr :=
  .op .add (.op .add (.op .add (.const (5 + j)) (.op .mul (.const 29) (.var 0)))
    (.op .mul (.const 8) (.var 1))) (.op .mul (.const 2) (.var 2))

@[simp] theorem vbE_cost (j : ℕ) : (vbE j).cost = 5 := rfl
@[simp] theorem cbE_cost (j : ℕ) (e : Expr) : (cbE j e).cost = e.cost + 10 := by
  simp [cbE]; omega
@[simp] theorem lensE_cost (j : ℕ) : (lensE j).cost = 13 := rfl

theorem vbE_val (j : ℕ) (σ : State) (h0 : σ.loc 0 = n) : (vbE j).val σ = ((vb n j : ℕ) : ℤ) := by
  simp [vbE, vb, h0]; ring

theorem cbE_val (j : ℕ) (e : Expr) (σ : State) (K : ℕ) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K)
    (a : ℕ) (he : e.val σ = a) : (cbE j e).val σ = ((cb n K j + a : ℕ) : ℤ) := by
  simp [cbE, cb, h0, h1, he]

theorem lensE_val (j : ℕ) (σ : State) (K b : ℕ) (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K)
    (h2 : σ.loc 2 = b) : (lensE j).val σ = ((lensB n K b + j : ℕ) : ℤ) := by
  simp [lensE, lensB, upB, h0, h1, h2]; ring

theorem space_facts {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) :
    K ≤ 32 * n + 16 ∧ 3 + 29 * n + 8 * K + 2 * b + 8 ≤ lim.space := by
  have := bigM_le n
  have := hok.hspace; unfold tbl0 upB at this
  have := hok.hK
  constructor <;> omega

theorem vbE_safe {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) (σ : State)
    (h0 : σ.loc 0 = n) (j : ℕ) (hj : j ≤ 26) : (vbE j).Safe lim σ := by
  have hW := (wordOk_of_ok hok).lin
  have : (0 : ℤ) ≤ lim.space := by positivity
  have : (2 + j : ℤ) * n ≤ 28 * n := by
    have : (2 + j : ℤ) ≤ 28 := by omega
    nlinarith
  simp [vbE, h0, abs_le, -abs_mul]
  constructorm* _ ∧ _ <;> push_cast <;> nlinarith

theorem cbE_safe {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) (σ : State)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (j : ℕ) (hj : j ≤ 7) (e : Expr) (hes : e.Safe lim σ)
    (a : ℕ) (he : e.val σ = a) (ha : a ≤ K) : (cbE j e).Safe lim σ := by
  have hW := (wordOk_of_ok hok).lin
  obtain ⟨hK, hsp⟩ := space_facts hok
  have : (j : ℤ) * K ≤ 7 * K := by
    have : (j : ℤ) ≤ 7 := by omega
    nlinarith
  have : (K : ℤ) ≤ 32 * n + 16 := by exact_mod_cast hK
  have : (a : ℤ) ≤ K := by exact_mod_cast ha
  have : (0 : ℤ) ≤ lim.space := by positivity
  simp [cbE, h0, h1, he, hes, abs_le, -abs_mul]
  constructorm* _ ∧ _ <;> push_cast <;> nlinarith

theorem lensE_safe {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) (σ : State)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (j : ℕ) (hj : j ≤ 5) :
    (lensE j).Safe lim σ := by
  have hW := (wordOk_of_ok hok).lin
  obtain ⟨hK, hsp⟩ := space_facts hok
  have : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at this
  simp [lensE, h0, h1, h2, abs_le, -abs_mul]
  constructorm* _ ∧ _ <;> push_cast <;> nlinarith

def BL (σ : State) (n K b p q C sy row Wc : ℕ) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧ σ.loc 5 = C ∧
    σ.loc 6 = sy ∧ σ.loc 7 = row ∧ σ.loc 8 = Wc

theorem BL.setv {σ : State} {K b p q C sy row Wc : ℕ} (h : BL σ n K b p q C sy row Wc) {x : ℕ}
    (hx : 9 ≤ x) (v : ℤ) : BL (σ.setv x v) n K b p q C sy row Wc := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [BL, State.setv_loc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Function.update_of_ne (by omega)]; assumption)

theorem BL.keep {σ σ' : State} {K b p q C sy row Wc : ℕ} (h : BL σ n K b p q C sy row Wc) {x : ℕ}
    (hx : 9 ≤ x) (he : ∀ i, i ≠ x → σ'.loc i = σ.loc i) : BL σ' n K b p q C sy row Wc := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [he _ (by omega)]; assumption)

structure BotCx (lim : Limits) (n K b p q d0 : ℕ) (S : Setup n) (C : ℕ) (mem : ℕ → ℤ)
    (xv yv : Fin n → ℕ) : Prop where
  ok : Ok lim n K b p q d0
  hb : S.b = b
  hθ : S.θ < 2 * bigM n
  fa : DPFacts S (gam p q)
  sp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space
  C1 : 1 ≤ C
  CK : C < K
  hx : ∀ g ∈ recent S C, mem (vb n 16 + g) = xv g ∧
    mem (vb n 17 + g) = ddig S (gam p q) g (xv g) ∧ xv g ∈ Dset S (gam p q) g
  hy : ∀ g ∈ own S C, mem (vb n 16 + g) = yv g ∧
    mem (vb n 17 + g) = ddig S (gam p q) g (yv g) ∧ yv g ∈ Dset S (gam p q) g

theorem groups_notRej {S : Setup n} {g : Fin n} (h : g ∈ groups S) : ¬ Rejected S g :=
  (Finset.mem_filter.1 h).2.1

theorem BotCx.cell {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) : IsCell n C :=
  ⟨cx.C1, by have := cx.ok.hK; have := cx.CK; omega⟩

theorem BotCx.hb4 {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) : 4 ≤ S.b := by
  rw [cx.hb]; exact cx.ok.hb

theorem BotCx.w_mem {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) (g : Fin n)
    (hg : g ∈ own S C ∪ recent S C) :
    mem (vb n 16 + g) = xChild S C xv yv g ∧
      mem (vb n 17 + g) = ddig S (gam p q) g (xChild S C xv yv g) ∧
      xChild S C xv yv g ∈ Dset S (gam p q) g := by
  rcases Finset.mem_union.1 hg with h | h
  · simp only [xChild, h, if_true]; exact cx.hy g h
  · simp only [xChild, not_own_of_recent S cx.C1 h, if_false]; exact cx.hx g h

theorem BotCx.lam {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) :
    (own S C).card + (recent S C).card ≤ bigLam b := by
  have := cx.fa.hlam C cx.cell; rwa [cx.hb] at this

def tailA : Stmt :=
  .seq (.set 9 (.load (lensE 2)))
  (.seq (.call iHorner [.var 0, .var 1, .var 2, .var 3, .var 4, vbE 20, .var 9] 13)
  (.seq (.set 9 (.load (lensE 3)))
  (.seq (.call iHorner [.var 0, .var 1, .var 2, .var 3, .var 4, vbE 21, .var 9] 14)
  (.seq (.set 9 (.load (lensE 4)))
  (.seq (.call iSum [vbE 22, .var 9, vbE 13] 15)
  (.seq (.call iSum [vbE 22, .var 9, vbE 16] 16)
  (.seq (.set 9 (.load (lensE 5)))
  (.seq (.call iSum [vbE 23, .var 9, vbE 13] 17)
  (.seq (.call iSum [vbE 23, .var 9, vbE 16] 18) .skip)))))))))

theorem nRows_le_space {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) (C' : ℕ) (h1 : 1 ≤ C')
    (h2 : C' < K) : nRows S (gam p q) C' ≤ lim.space := by
  have hK := cx.ok.hK
  have hmem : C' ∈ Finset.Ico 1 (8 * bigM n) := Finset.mem_Ico.2 ⟨h1, by omega⟩
  have := Finset.single_le_sum (f := fun C => nRows S (gam p q) C * (W S C + 1))
    (fun _ _ => Nat.zero_le _) hmem
  have := cx.sp
  unfold tableTotal at *
  nlinarith

theorem horner_call {lim : Limits} {P : Program} {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ}
    {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv)
    (hH : SpecHornerG P) (hd : d < lim.depth) {top : ℕ} (env : CellEnv mem n K b S p q C top)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) (σ : State) {sy row Wc : ℕ}
    (hBL : BL σ n K b p q C sy row Wc) (hm : σ.mem = mem)
    (h9 : σ.loc 9 = ((recList S (2 * C + j)).length : ℤ)) {x : ℕ} (hx9 : 9 < x) {s : Stmt}
    {T : ℕ} {Q : State → Prop}
    (hT : 50 * (bigLam b + 1) + 70 ≤ T)
    (k : ∀ σ' : State, BL σ' n K b p q C sy row Wc → σ'.loc 9 = σ.loc 9 →
      σ'.loc x = tidx S (gam p q) (2 * C + j) (xChild S C xv yv) → σ'.mem = mem →
      (∀ i, i ≠ x → σ'.loc i = σ.loc i) →
      Ends lim P d s σ' (T - (50 * (bigLam b + 1) + 70)) Q) :
    Ends lim P d (.seq (.call iHorner [.var 0, .var 1, .var 2, .var 3, .var 4, vbE (20 + j), .var 9] x) s)
      σ T Q := by
  obtain ⟨bH, hbH, HH⟩ := hH
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hBL
  have hcell := cx.cell
  have h2C := child_lt n C cx.C1 hcell.2 hl
  have hK := cx.ok.hK
  have hC1 := cx.C1
  have hlen : (recList S (2 * C + j)).length ≤ bigLam b := by
    unfold recList; rw [length_sort']
    exact le_trans (card_rec_child S cx.hb4 cx.hθ C hcell hl j hj) cx.lam
  have hArr : ArrL mem (vb n (20 + j)) (recList S (2 * C + j)) := by
    obtain ⟨c1, c2, -⟩ := env.ch hl
    interval_cases j
    · simpa using c1
    · exact c2
  have hsp := (space_facts cx.ok).2
  have hlenn : (recList S (2 * C + j)).length ≤ n := len_le_n _
  refine Ends.callG (R := fun m v => v = idxOf S (gam p q) (recList S (2 * C + j))
      (xChild S C xv yv) ∧ m = mem) (T₁ := 50 * ((recList S (2 * C + j)).length + 1))
    (vals := stdArgs n K b p q ++ [((vb n (20 + j) : ℕ) : ℤ),
      (((recList S (2 * C + j)).length : ℕ) : ℤ)]) ?_ ?_ hbH hd ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try simp
    exact vbE_safe cx.ok σ h0 _ (by omega)
  · simp [stdArgs, h0, h1, h2, h3, h4, h9, vbE_val _ σ h0]
  · simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]
    omega
  · rw [hm]
    refine Ends.mono (HH lim (d + 1) d0 n K b p q S mem (vb n (20 + j)) (recList S (2 * C + j))
      (xChild S C xv yv) cx.ok cx.hb cx.hθ env.sm hArr ?_ ?_ ?_) le_rfl ?_
    · have : j * n ≤ n := by interval_cases j <;> simp
      have : (20 + j) * n = 20 * n + j * n := by ring
      unfold vb; omega
    · intro g hg
      have hgr : g ∈ recent S (2 * C + j) := (mem_sort' _ _).1 hg
      have hgu := rec_child_sub S cx.hb4 cx.hθ C hcell hl j hj hgr
      have hgg : g ∈ groups S := by
        rcases Finset.mem_union.1 hgu with h | h
        · exact recent_sub S C h
        · exact own_sub S C h
      obtain ⟨-, h2', h3'⟩ := cx.w_mem g (by rw [Finset.mem_union] at hgu ⊢; tauto)
      exact ⟨hgg, h2', h3'⟩
    · exact nRows_le_space cx _ (by omega) (by omega)
    · rintro σ' ⟨e1, e2⟩; exact ⟨e1, e2⟩
  · rintro σ'' he ⟨e1, e2⟩
    exact Ends.mono (k σ'' (BL.keep ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ (by omega) he)
      (he 9 (by omega)) e1 e2 he) (by
        simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]
        omega) (fun _ h => h)

theorem sum_call {lim : Limits} {P : Program} {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ}
    {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv)
    (hS : P[iSum]? = some bodySum) (hd : d < lim.depth) {top : ℕ}
    (env : CellEnv mem n K b S p q C top)
    (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) (arr : ℕ) (harr : arr ≤ 26) (f : Fin n → ℤ)
    (hf : ∀ g ∈ onList S C (2 * C + j), mem (vb n arr + g) = f g ∧ 0 ≤ f g ∧ f g ≤ n)
    (σ : State) {sy row Wc : ℕ}
    (hBL : BL σ n K b p q C sy row Wc) (hm : σ.mem = mem)
    (h9 : σ.loc 9 = ((onList S C (2 * C + j)).length : ℤ)) {x : ℕ} (hx9 : 9 < x) {s : Stmt}
    {T : ℕ} {Q : State → Prop}
    (hT : 30 * (bigLam b + 1) + 50 ≤ T)
    (k : ∀ σ' : State, BL σ' n K b p q C sy row Wc → σ'.loc 9 = σ.loc 9 →
      σ'.loc x = ((onList S C (2 * C + j)).map f).sum → σ'.mem = mem →
      (∀ i, i ≠ x → σ'.loc i = σ.loc i) →
      Ends lim P d s σ' (T - (30 * (bigLam b + 1) + 50)) Q) :
    Ends lim P d (.seq (.call iSum [vbE (22 + j), .var 9, vbE arr] x) s) σ T Q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hBL
  have hcell := cx.cell
  have hlen : (onList S C (2 * C + j)).length ≤ bigLam b := by
    unfold onList; rw [length_sort']
    exact le_trans (card_on S cx.hb4 cx.hθ C hcell hl j hj) (by have := cx.lam; omega)
  have hArr : ArrL mem (vb n (22 + j)) (onList S C (2 * C + j)) := by
    obtain ⟨-, -, c3, c4, -⟩ := env.ch hl
    interval_cases j
    · simpa using c3
    · exact c4
  have hsp := (space_facts cx.ok).2
  have hlenn : (onList S C (2 * C + j)).length ≤ n := len_le_n _
  have hW := wordOk_of_ok cx.ok
  refine Ends.callG (R := fun m v => v = ((onList S C (2 * C + j)).map f).sum ∧ m = mem)
    (T₁ := 30 * ((onList S C (2 * C + j)).length + 1))
    (vals := [((vb n (22 + j) : ℕ) : ℤ), (((onList S C (2 * C + j)).length : ℕ) : ℤ),
      ((vb n arr : ℕ) : ℤ)]) ?_ ?_ hS hd ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact vbE_safe cx.ok σ h0 _ (by omega)
    · simp
    · exact vbE_safe cx.ok σ h0 _ (by omega)
  · simp [h9, vbE_val _ σ h0]
  · simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]
    omega
  · rw [hm]
    refine Ends.mono (sum_spec hS mem (vb n (22 + j)) (vb n arr) (onList S C (2 * C + j)) f hW
      hArr ?_ ?_ hlenn (fun g hg => (hf g hg).1) (fun g hg => (hf g hg).2)) le_rfl ?_
    · have : j * n ≤ n := by interval_cases j <;> simp
      have : (22 + j) * n = 22 * n + j * n := by ring
      unfold vb; omega
    · have : arr * n ≤ 26 * n := Nat.mul_le_mul_right _ harr
      unfold vb; omega
    · rintro σ' ⟨e1, e2⟩; exact ⟨e1, e2⟩
  · rintro σ'' he ⟨e1, e2⟩
    exact Ends.mono (k σ'' (BL.keep ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ (by omega) he)
      (he 9 (by omega)) e1 e2 he) (by
        simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]
        omega) (fun _ h => h)

theorem on_mem_recent {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) (hl : ¬ IsLeaf n C)
    (j : ℕ) (hj : j < 2) (g : Fin n) (hg : g ∈ onList S C (2 * C + j)) : g ∈ recent S C :=
  on_sub S cx.hb4 cx.hθ C cx.cell hl j hj ((mem_sort' _ _).1 hg)

theorem gsz_f {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) {top : ℕ}
    (env : CellEnv mem n K b S p q C top) (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) :
    ∀ g ∈ onList S C (2 * C + j), mem (vb n 13 + g) = (gsize S g : ℤ) ∧ 0 ≤ (gsize S g : ℤ) ∧
      (gsize S g : ℤ) ≤ n := by
  intro g hg
  have hr := on_mem_recent cx hl j hj g hg
  refine ⟨env.sm.gsz g (groups_notRej (recent_sub S C hr)), by positivity,
    by exact_mod_cast gsize_le S g⟩

theorem val_f {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) (hl : ¬ IsLeaf n C)
    (j : ℕ) (hj : j < 2) :
    ∀ g ∈ onList S C (2 * C + j), mem (vb n 16 + g) = (xv g : ℤ) ∧ 0 ≤ (xv g : ℤ) ∧
      (xv g : ℤ) ≤ n := by
  intro g hg
  have hr := on_mem_recent cx hl j hj g hg
  obtain ⟨e1, -, e3⟩ := cx.hx g hr
  refine ⟨e1, by positivity, ?_⟩
  have := le_trans (Dset_le S _ e3) (gsize_le S g)
  exact_mod_cast this

theorem tailA_spec {lim : Limits} {P : Program} {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ}
    {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv)
    (hS : P[iSum]? = some bodySum) (hH : SpecHornerG P) (hd : d < lim.depth) {top : ℕ}
    (env : CellEnv mem n K b S p q C top) (hl : ¬ IsLeaf n C)
    (σ : State) {sy row Wc : ℕ} (hBL : BL σ n K b p q C sy row Wc) (hm : σ.mem = mem) :
    Ends lim P d tailA σ (220 * (bigLam b + 1) + 400) (fun σ' => BL σ' n K b p q C sy row Wc ∧
      σ'.loc 10 = σ.loc 10 ∧
      σ'.loc 13 = tidx S (gam p q) (2 * C) (xChild S C xv yv) ∧
      σ'.loc 14 = tidx S (gam p q) (2 * C + 1) (xChild S C xv yv) ∧
      σ'.loc 15 = dU S C (2 * C) ∧ σ'.loc 16 = dR S C (2 * C) xv ∧
      σ'.loc 17 = dU S C (2 * C + 1) ∧ σ'.loc 18 = dR S C (2 * C + 1) xv ∧ σ'.mem = mem) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := env.ch hl
  have hsp := (space_facts cx.ok).2
  have hBL0 := hBL
  obtain ⟨h0, h1, h2, -⟩ := hBL
  have hlA : ∀ (σ : State) (j : ℕ), j ≤ 5 → BL σ n K b p q C sy row Wc →
      (lensE j).Safe lim σ ∧ lim.Addr ((lensE j).val σ) ∧
      ((lensE j).val σ).toNat = lensB n K b + j := by
    intro σ j hj hb
    obtain ⟨g0, g1, g2, -⟩ := hb
    refine ⟨lensE_safe cx.ok σ g0 g1 g2 j hj, ?_, by rw [lensE_val j σ K b g0 g1 g2]; omega⟩
    rw [lensE_val j σ K b g0 g1 g2]
    unfold Limits.Addr lensB upB; constructor <;> push_cast <;> omega
  unfold tailA
  obtain ⟨a1, a2, a3⟩ := hlA σ 2 (by norm_num) hBL0
  refine Ends.setB (by simp [a1, a2]) (by simp) ?_
  refine horner_call cx hH hd env hl 0 (by norm_num) _ (BL.setv hBL0 (by norm_num) _) (by simp [hm])
    (by simp [a3, hm, c5]) (by norm_num) (by simp; omega) ?_
  intro σ1 b1 e19 e1x m1 k1
  obtain ⟨a1, a2, a3⟩ := hlA σ1 3 (by norm_num) b1
  refine Ends.setB (by simp [a1, a2]) (by simp; omega) ?_
  refine horner_call cx hH hd env hl 1 (by norm_num) _ (BL.setv b1 (by norm_num) _) (by simp [m1])
    (by simp [a3, m1, c6]) (by norm_num) (by simp; omega) ?_
  intro σ2 b2 e29 e2x m2 k2
  obtain ⟨a1, a2, a3⟩ := hlA σ2 4 (by norm_num) b2
  refine Ends.setB (by simp [a1, a2]) (by simp; omega) ?_
  refine sum_call cx hS hd env hl 0 (by norm_num) 13 (by norm_num) _ (gsz_f cx env hl 0 (by norm_num))
    _ (BL.setv b2 (by norm_num) _) (by simp [m2]) (by simp [a3, m2, c7]) (by norm_num)
    (by simp; omega) ?_
  intro σ3 b3 e39 e3x m3 k3
  refine sum_call cx hS hd env hl 0 (by norm_num) 16 (by norm_num) _ (val_f cx hl 0 (by norm_num))
    _ b3 m3 (by rw [e39]; simp [a3, m2, c7]) (by norm_num) (by simp; omega) ?_
  intro σ4 b4 e49 e4x m4 k4
  obtain ⟨a1, a2, a3⟩ := hlA σ4 5 (by norm_num) b4
  refine Ends.setB (by simp [a1, a2]) (by simp; omega) ?_
  refine sum_call cx hS hd env hl 1 (by norm_num) 13 (by norm_num) _ (gsz_f cx env hl 1 (by norm_num))
    _ (BL.setv b4 (by norm_num) _) (by simp [m4]) (by simp [a3, m4, c8]) (by norm_num)
    (by simp; omega) ?_
  intro σ5 b5 e59 e5x m5 k5
  refine sum_call cx hS hd env hl 1 (by norm_num) 16 (by norm_num) _ (val_f cx hl 1 (by norm_num))
    _ b5 m5 (by rw [e59]; simp [a3, m4, c8]) (by norm_num) (by simp; omega) ?_
  intro σ6 b6 e69 e6x m6 k6
  refine Ends.skip' ⟨b6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m6⟩
  · rw [k6 10 (by omega), k5 10 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      k4 10 (by omega), k3 10 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      k2 10 (by omega), State.setv_loc, Function.update_of_ne (by omega), k1 10 (by omega),
      State.setv_loc, Function.update_of_ne (by omega)]
  · rw [k6 13 (by omega), k5 13 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      k4 13 (by omega), k3 13 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      k2 13 (by omega), State.setv_loc, Function.update_of_ne (by omega), e1x]; rfl
  · rw [k6 14 (by omega), k5 14 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      k4 14 (by omega), k3 14 (by omega), State.setv_loc, Function.update_of_ne (by omega), e2x]
  · rw [k6 15 (by omega), k5 15 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      k4 15 (by omega), e3x, dU_eq]; rfl
  · rw [k6 16 (by omega), k5 16 (by omega), State.setv_loc, Function.update_of_ne (by omega),
      e4x, dR_eq]; rfl
  · rw [k6 17 (by omega), e5x, dU_eq]
  · rw [e6x, dR_eq]

def chE (j : ℕ) : Expr := .op .add (.op .mul (.const 2) (.var 5)) (.const j)

@[simp] theorem chE_cost (j : ℕ) : (chE j).cost = 5 := rfl

theorem chE_val (j : ℕ) (σ : State) (C : ℕ) (h5 : σ.loc 5 = C) : (chE j).val σ = ((2 * C + j : ℕ) : ℤ) := by
  simp [chE, h5]

theorem chE_safe {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) (σ : State) (C : ℕ)
    (h5 : σ.loc 5 = C) (hC : C < K) (j : ℕ) (hj : j ≤ 1) : (chE j).Safe lim σ := by
  have hW := (wordOk_of_ok hok).lin
  obtain ⟨hK, hsp⟩ := space_facts hok
  have : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at this
  have : (C : ℤ) < K := by exact_mod_cast hC
  have : (j : ℤ) ≤ 1 := by exact_mod_cast hj
  simp [chE, h5, abs_le, -abs_mul]
  constructorm* _ ∧ _ <;> push_cast <;> omega

def tailB : Stmt :=
  .seq (.set 19 (.load (cbE 5 (chE 0))))
  (.seq (.set 20 (.load (cbE 5 (chE 1))))
  (.seq (.set 21 (.op .add (.load (cbE 6 (chE 0))) (.op .mul (.var 13) (.op .add (.var 19) (.const 1)))))
  (.seq (.set 22 (.op .add (.load (cbE 6 (chE 1))) (.op .mul (.var 14) (.op .add (.var 20) (.const 1)))))
  (.call iT0 [.var 10, .var 6, .var 7, .var 8, .var 21, .var 19, .op .sub (.var 15) (.var 16), .var 16,
    .var 22, .var 20, .op .sub (.var 17) (.var 18), .var 18] 23))))

theorem W_le' (S : Setup n) (C : ℕ) : W S C ≤ n := by
  unfold W; exact (Finset.card_le_univ _).trans (by simp)

theorem ysize_le (S : Setup n) (C : ℕ) (y : Fin n → ℕ) (hy : ∀ g ∈ own S C, y g ≤ gsize S g) :
    ysize S C y ≤ n * n := by
  unfold ysize
  calc ∑ g ∈ own S C, y g ≤ (own S C).card • n :=
        Finset.sum_le_card_nsmul _ _ _ (fun g hg => (hy g hg).trans (gsize_le S g))
    _ ≤ n * n := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_n _)

theorem child_row {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv) {top : ℕ}
    (env : CellEnv mem n K b S p q C top) (hl : ¬ IsLeaf n C) (j : ℕ) (hj : j < 2) :
    0 ≤ mem (cb n K 6 + (2 * C + j)) ∧
    tbl0 n K b ≤ (mem (cb n K 6 + (2 * C + j))).toNat ∧
    (mem (cb n K 6 + (2 * C + j))).toNat +
      tidx S (gam p q) (2 * C + j) (xChild S C xv yv) * (W S (2 * C + j) + 1) + W S (2 * C + j) < top ∧
    IsBoundary S (gam p q) (2 * C + j) (xChild S C xv yv) ∧
    ∀ t ≤ W S (2 * C + j), mem ((mem (cb n K 6 + (2 * C + j))).toNat +
      tidx S (gam p q) (2 * C + j) (xChild S C xv yv) * (W S (2 * C + j) + 1) + t) =
      enc (F S (gam p q) (2 * C + j) (xChild S C xv yv) t) := by
  have hT : TabOk mem n K b S (gam p q) (2 * C + j) top := by
    obtain ⟨t1, t2⟩ := env.tab hl
    interval_cases j
    · simpa using t1
    · exact t2
  obtain ⟨a1, a2, a3, a4⟩ := hT
  have hB : IsBoundary S (gam p q) (2 * C + j) (xChild S C xv yv) :=
    xChild_boundary S (gam p q) cx.hb4 cx.hθ C cx.cell hl j hj xv yv
      (fun g hg => (cx.hx g hg).2.2) (fun g hg => (cx.hy g hg).2.2)
  have hlt := tidx_lt S (gam p q) _ _ hB
  refine ⟨a1, a2, ?_, hB, fun t ht => a4 _ hB t ht⟩
  have : (tidx S (gam p q) (2 * C + j) (xChild S C xv yv) + 1) * (W S (2 * C + j) + 1) ≤
      nRows S (gam p q) (2 * C + j) * (W S (2 * C + j) + 1) := Nat.mul_le_mul_right _ hlt
  nlinarith

theorem Gy_eq_T0 (S : Setup n) (γ : ℝ) (C : ℕ) (hl : ¬ IsLeaf n C) (xv yv : Fin n → ℕ) (t : ℕ) :
    Gy S γ C xv yv t = (Finset.range (W S (2 * C) + 1)).sup (fun t0 =>
      (Finset.range (W S (2 * C + 1) + 1)).sup
      (termT0 (Loc S C xv yv) (ysize S C yv) (W S (2 * C)) (W S (2 * C + 1))
        (dU S C (2 * C) - dR S C (2 * C) xv) (dR S C (2 * C) xv)
        (dU S C (2 * C + 1) - dR S C (2 * C + 1) xv) (dR S C (2 * C + 1) xv)
        (F S γ (2 * C) (xChild S C xv yv)) (F S γ (2 * C + 1) (xChild S C xv yv)) t t0)) := by
  unfold Gy; rw [if_neg hl]; rfl

set_option maxHeartbeats 1000000 in
theorem tailB_call {lim : Limits} {P : Program} {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ}
    {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv)
    (hP0 : P[iT0]? = some bodyT0) (hP1 : P[iT1]? = some bodyT1) (hd : d + 1 < lim.depth) {top : ℕ}
    (env : CellEnv mem n K b S p q C top) (hl : ¬ IsLeaf n C)
    (σ : State) {sy row Wc : ℕ} (hm : σ.mem = mem)
    (l6 : σ.loc 6 = sy) (l7 : σ.loc 7 = row) (l8 : σ.loc 8 = Wc)
    (l10 : σ.loc 10 = Loc S C xv yv)
    (l15 : σ.loc 15 = dU S C (2 * C)) (l16 : σ.loc 16 = dR S C (2 * C) xv)
    (l17 : σ.loc 17 = dU S C (2 * C + 1)) (l18 : σ.loc 18 = dR S C (2 * C + 1) xv)
    (l19 : σ.loc 19 = W S (2 * C)) (l20 : σ.loc 20 = W S (2 * C + 1))
    (l21 : σ.loc 21 = (((mem (cb n K 6 + 2 * C)).toNat +
      tidx S (gam p q) (2 * C) (xChild S C xv yv) * (W S (2 * C) + 1) : ℕ) : ℤ))
    (l22 : σ.loc 22 = (((mem (cb n K 6 + (2 * C + 1))).toNat +
      tidx S (gam p q) (2 * C + 1) (xChild S C xv yv) * (W S (2 * C + 1) + 1) : ℕ) : ℤ))
    (hsy : sy = ysize S C yv) (hWc : Wc = W S C) (htop : top ≤ row) (hrow : row + Wc < lim.space)
    {Z : ℕ → WithBot ℤ} (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d (.call iT0 [.var 10, .var 6, .var 7, .var 8, .var 21, .var 19,
      .op .sub (.var 15) (.var 16), .var 16, .var 22, .var 20, .op .sub (.var 17) (.var 18), .var 18] 23)
      σ (150 * ((W S (2 * C) + 1) * (W S (2 * C + 1) + 1)) + 120)
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔ Gy S (gam p q) C xv yv t)) ∧
        ∀ a, (a < row ∨ row + Wc < a) → σ'.mem a = mem a) := by
  have hn3 : (n : ℤ) ^ 2 + (n : ℤ) ^ 3 ≤ ((n : ℤ) + 1) ^ 3 := by
    have : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hWnn := hW.nn
  have hcell := cx.cell
  obtain ⟨-, -, r0hi, r0B, r0F⟩ := child_row cx env hl 0 (by norm_num)
  obtain ⟨-, -, r1hi, r1B, r1F⟩ := child_row cx env hl 1 (by norm_num)
  simp only [add_zero] at r0hi r0B r0F
  have hxb : ∀ g ∈ recent S C, xv g ≤ gsize S g := fun g hg => Dset_le S _ (cx.hx g hg).2.2
  have hyb : ∀ g ∈ own S C, yv g ≤ gsize S g := fun g hg => Dset_le S _ (cx.hy g hg).2.2
  have hn0 : (0 : ℤ) ≤ n := by positivity
  obtain ⟨hL1, hL2⟩ := Loc_bounds S C xv yv hyb hxb
  obtain ⟨hU0a, hU0b⟩ := dU_bounds S C (2 * C)
  obtain ⟨hU1a, hU1b⟩ := dU_bounds S C (2 * C + 1)
  obtain ⟨hR0a, hR0b⟩ := dR_bounds S C (2 * C) xv (fun g hg =>
    hxb g (on_sub S cx.hb4 cx.hθ C hcell hl 0 (by norm_num) (by simpa using hg)))
  obtain ⟨hR1a, hR1b⟩ := dR_bounds S C (2 * C + 1) xv (fun g hg =>
    hxb g (on_sub S cx.hb4 cx.hθ C hcell hl 1 (by norm_num) hg))
  have hnn : (n : ℤ) * n ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
  have hys := ysize_le S C yv hyb
  have hWC := W_le' S C
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have sub0 : (Expr.op .sub (.var 15) (.var 16)).Safe lim σ := by
    simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨trivial, trivial, ?_⟩
    rw [l15, l16, abs_le]; constructor <;> linarith
  have sub1 : (Expr.op .sub (.var 17) (.var 18)).Safe lim σ := by
    simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨trivial, trivial, ?_⟩
    rw [l17, l18, abs_le]; constructor <;> linarith
  set TB0 := (mem (cb n K 6 + 2 * C)).toNat with hTB0
  set TB1 := (mem (cb n K 6 + (2 * C + 1))).toNat with hTB1
  set i0 := tidx S (gam p q) (2 * C) (xChild S C xv yv) with hi0
  set i1 := tidx S (gam p q) (2 * C + 1) (xChild S C xv yv) with hi1
  set W0 := W S (2 * C) with hW0
  set W1 := W S (2 * C + 1) with hW1
  set F0 := F S (gam p q) (2 * C) (xChild S C xv yv) with hF0
  set F1 := F S (gam p q) (2 * C + 1) (xChild S C xv yv) with hF1
  have hW0n : W0 ≤ n := W_le' S _
  have hW1n : W1 ≤ n := W_le' S _
  refine Ends.callGL (R := fun m _ => (∀ t ≤ Wc, m (row + t) = encM (Z t ⊔
      (Finset.range (W0 + 1)).sup (fun t0 => (Finset.range (W1 + 1)).sup
        (termT0 (Loc S C xv yv) sy W0 W1 (dU S C (2 * C) - dR S C (2 * C) xv) (dR S C (2 * C) xv)
          (dU S C (2 * C + 1) - dR S C (2 * C + 1) xv) (dR S C (2 * C + 1) xv) F0 F1 t t0)))) ∧
      ∀ a, (a < row ∨ row + Wc < a) → m a = mem a)
    (T₁ := 150 * ((W0 + 1) * (W1 + 1)) + 10)
    (vals := [Loc S C xv yv, (sy : ℤ), (row : ℤ), (Wc : ℤ), ((TB0 + i0 * (W0 + 1) : ℕ) : ℤ),
      (W0 : ℤ), dU S C (2 * C) - dR S C (2 * C) xv, dR S C (2 * C) xv,
      ((TB1 + i1 * (W1 + 1) : ℕ) : ℤ), (W1 : ℤ), dU S C (2 * C + 1) - dR S C (2 * C + 1) xv,
      dR S C (2 * C + 1) xv]) ?_ ?_ hP0 (by omega) ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact trivial | exact sub0 | exact sub1
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, l10, l6, l7, l8, l21, l19, l15, l16,
      l22, l20, l17, l18]
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega
  · rw [hm]
    refine Ends.mono (T0_spec hP0 hP1 hd mem (Loc S C xv yv) sy row Wc (TB0 + i0 * (W0 + 1)) W0
      (TB1 + i1 * (W1 + 1)) W1 _ _ _ _ F0 F1 Z hW ?_ ?_ ?_ hW0n hW1n ?_ ?_ ?_ ?_ hrow ?_ ?_
      (fun t0 ht0 => r0F t0 ht0) ?_ (fun t1 ht1 => r1F t1 ht1) ?_ hZ) le_rfl (fun σ' h => h)
    · rw [abs_le]; constructor <;> linarith
    · rw [hsy]; exact le_trans hys (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
    · omega
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · omega
    · omega
    · intro t0 _ v hv
      obtain ⟨a, b⟩ := F_bounds S (gam p q) (2 * C) _ r0B t0 v hv
      exact ⟨a, b.trans hn3⟩
    · intro t1 _ v hv
      obtain ⟨a, b⟩ := F_bounds S (gam p q) (2 * C + 1) _ r1B t1 v hv
      exact ⟨a, b.trans hn3⟩
  · rintro σ'' - ⟨e1, e2⟩
    refine ⟨fun t ht => ?_, e2⟩
    rw [e1 t ht, Gy_eq_T0 S (gam p q) C hl xv yv t, ← hsy]

set_option maxHeartbeats 1000000 in
theorem tailB_spec {lim : Limits} {P : Program} {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ}
    {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv)
    (hP0 : P[iT0]? = some bodyT0) (hP1 : P[iT1]? = some bodyT1) (hd : d + 1 < lim.depth) {top : ℕ}
    (env : CellEnv mem n K b S p q C top) (hl : ¬ IsLeaf n C)
    (σ : State) {sy row Wc : ℕ} (hBL : BL σ n K b p q C sy row Wc) (hm : σ.mem = mem)
    (h10 : σ.loc 10 = Loc S C xv yv)
    (h13 : σ.loc 13 = tidx S (gam p q) (2 * C) (xChild S C xv yv))
    (h14 : σ.loc 14 = tidx S (gam p q) (2 * C + 1) (xChild S C xv yv))
    (h15 : σ.loc 15 = dU S C (2 * C)) (h16 : σ.loc 16 = dR S C (2 * C) xv)
    (h17 : σ.loc 17 = dU S C (2 * C + 1)) (h18 : σ.loc 18 = dR S C (2 * C + 1) xv)
    (hsy : sy = ysize S C yv) (hWc : Wc = W S C) (htop : top ≤ row) (hrow : row + Wc < lim.space)
    {Z : ℕ → WithBot ℤ} (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d tailB σ (150 * ((W S (2 * C) + 1) * (W S (2 * C + 1) + 1)) + 200)
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔ Gy S (gam p q) C xv yv t)) ∧
        ∀ a, (a < row ∨ row + Wc < a) → σ'.mem a = mem a) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hBL
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hword := hok.hword
  push_cast at hword
  have hsp := (space_facts hok).2
  have hcell := cx.cell
  have hK := hok.hK
  have hC1 := cx.C1
  have hCK := cx.CK
  have h2C := child_lt n C hC1 hcell.2 hl
  obtain ⟨r0nn, r0lo, r0hi, r0B, r0F⟩ := child_row cx env hl 0 (by norm_num)
  obtain ⟨r1nn, r1lo, r1hi, r1B, r1F⟩ := child_row cx env hl 1 (by norm_num)
  simp only [add_zero] at r0nn r0lo r0hi r0B r0F
  set TB0 := (mem (cb n K 6 + 2 * C)).toNat with hTB0
  set TB1 := (mem (cb n K 6 + (2 * C + 1))).toNat with hTB1
  set i0 := tidx S (gam p q) (2 * C) (xChild S C xv yv) with hi0
  set i1 := tidx S (gam p q) (2 * C + 1) (xChild S C xv yv) with hi1
  set W0 := W S (2 * C) with hW0
  set W1 := W S (2 * C + 1) with hW1
  have hW0n : W0 ≤ n := W_le' S _
  have hW1n : W1 ≤ n := W_le' S _
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hcb : ∀ j : ℕ, j ≤ 6 → ∀ C' : ℕ, C' < K → cb n K j + C' < lim.space := by
    intro j hj C' hC'
    have : j * K ≤ 6 * K := Nat.mul_le_mul_right _ hj
    unfold cb; omega
  unfold tailB

  have e19 : (Expr.load (cbE 5 (chE 0))).val σ = (W0 : ℤ) := by
    simp only [Expr.val]
    rw [cbE_val (n := n) 5 _ σ K h0 h1 (2 * C + 0) (chE_val 0 σ C h5), tn1]
    rw [hm]; simpa using env.sm.wc (2 * C) (by omega) (by omega)
  refine Ends.setB ⟨cbE_safe hok σ h0 h1 5 (by norm_num) _ (chE_safe hok σ C h5 hCK 0 (by norm_num))
    _ (chE_val 0 σ C h5) (by omega), by
      rw [cbE_val (n := n) 5 _ σ K h0 h1 (2 * C + 0) (chE_val 0 σ C h5)]
      constructor <;> push_cast <;> have := hcb 5 (by norm_num) (2 * C + 0) (by omega) <;> omega⟩
    (by simp) ?_
  rw [e19]
  set σ1 := σ.setv 19 (W0 : ℤ) with hσ1
  have e20 : (Expr.load (cbE 5 (chE 1))).val σ1 = (W1 : ℤ) := by
    simp only [Expr.val]
    rw [cbE_val (n := n) 5 _ σ1 K (by simp [hσ1, h0]) (by simp [hσ1, h1]) (2 * C + 1)
      (chE_val 1 σ1 C (by simp [hσ1, h5])), tn1]
    simp only [hσ1, State.setv_mem, hm]; exact env.sm.wc (2 * C + 1) (by omega) (by omega)
  refine Ends.setB ⟨cbE_safe hok σ1 (by simp [hσ1, h0]) (by simp [hσ1, h1]) 5 (by norm_num) _
    (chE_safe hok σ1 C (by simp [hσ1, h5]) hCK 1 (by norm_num))
    _ (chE_val 1 σ1 C (by simp [hσ1, h5])) (by omega), by
      rw [cbE_val (n := n) 5 _ σ1 K (by simp [hσ1, h0]) (by simp [hσ1, h1]) (2 * C + 1)
        (chE_val 1 σ1 C (by simp [hσ1, h5]))]
      constructor <;> push_cast <;> have := hcb 5 (by norm_num) (2 * C + 1) (by omega) <;> omega⟩
    (by simp) ?_
  rw [e20]
  set σ2 := σ1.setv 20 (W1 : ℤ) with hσ2
  have hA0 : TB0 + i0 * (W0 + 1) + W0 < row := by omega
  have hA1 : TB1 + i1 * (W1 + 1) + W1 < row := by omega
  have hrowZ : ((row + Wc : ℕ) : ℤ) < lim.space := by exact_mod_cast hrow
  have hA0Z : ((TB0 + i0 * (W0 + 1) + W0 : ℕ) : ℤ) < row := by exact_mod_cast hA0
  have hA1Z : ((TB1 + i1 * (W1 + 1) + W1 : ℕ) : ℤ) < row := by exact_mod_cast hA1
  push_cast at hrowZ hA0Z hA1Z
  have hp0 : (0 : ℤ) ≤ (i0 : ℤ) * ((W0 : ℤ) + 1) := by positivity
  have hp1 : (0 : ℤ) ≤ (i1 : ℤ) * ((W1 : ℤ) + 1) := by positivity
  have hm0 : mem (cb n K 6 + 2 * C) = (TB0 : ℤ) := by rw [hTB0, Int.toNat_of_nonneg r0nn]
  have hm1 : mem (cb n K 6 + (2 * C + 1)) = (TB1 : ℤ) := by rw [hTB1, Int.toNat_of_nonneg r1nn]
  have q0 : σ2.loc 0 = n := by simp [hσ2, hσ1, h0]
  have q1 : σ2.loc 1 = K := by simp [hσ2, hσ1, h1]
  have q5 : σ2.loc 5 = C := by simp [hσ2, hσ1, h5]
  have hm2 : σ2.mem = mem := by simp [hσ2, hσ1, hm]
  have v0 := cbE_val (n := n) 6 _ σ2 K q0 q1 (2 * C + 0) (chE_val 0 σ2 C q5)
  simp only [add_zero] at v0
  have e21 : (Expr.op .add (.load (cbE 6 (chE 0)))
      (.op .mul (.var 13) (.op .add (.var 19) (.const 1)))).val σ2 =
      ((TB0 + i0 * (W0 + 1) : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval]
    rw [v0, tn1, hm2, hm0]
    simp [hσ2, hσ1, h13]
  have l13 : σ2.loc 13 = i0 := by simp [hσ2, hσ1, h13]
  have l19 : σ2.loc 19 = W0 := by simp [hσ2, hσ1]
  have s21 : (Expr.op .add (.load (cbE 6 (chE 0)))
      (.op .mul (.var 13) (.op .add (.var 19) (.const 1)))).Safe lim σ2 := by
    simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨⟨cbE_safe hok σ2 q0 q1 6 (by norm_num) _ (chE_safe hok σ2 C q5 hCK 0 (by norm_num))
      _ (chE_val 0 σ2 C q5) (by omega), ?_⟩, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [v0]; have := hcb 6 (by norm_num) (2 * C) (by omega)
      constructor <;> push_cast <;> omega
    · push_cast; omega
    · rw [l19, abs_le]; constructor <;> omega
    · have : (0 : ℤ) ≤ TB0 := by positivity
      have : (0 : ℤ) ≤ W0 := by positivity
      rw [l13, l19, abs_le]; push_cast; constructor <;> linarith
    · have : (0 : ℤ) ≤ TB0 := by positivity
      have : (0 : ℤ) ≤ W0 := by positivity
      rw [v0, tn1, hm2, hm0, l13, l19, abs_le]; push_cast; constructor <;> linarith
  refine Ends.setB s21 (by simp only [Expr.cost, cbE_cost, chE_cost]; omega) ?_
  rw [e21]
  set σ3 := σ2.setv 21 ((TB0 + i0 * (W0 + 1) : ℕ) : ℤ) with hσ3
  have r0 : σ3.loc 0 = n := by simp [hσ3, q0]
  have r1 : σ3.loc 1 = K := by simp [hσ3, q1]
  have r5 : σ3.loc 5 = C := by simp [hσ3, q5]
  have hm3 : σ3.mem = mem := by simp [hσ3, hm2]
  have v1 := cbE_val (n := n) 6 _ σ3 K r0 r1 (2 * C + 1) (chE_val 1 σ3 C r5)
  have l14 : σ3.loc 14 = i1 := by simp [hσ3, hσ2, hσ1, h14]
  have l20 : σ3.loc 20 = W1 := by simp [hσ3, hσ2, hσ1]
  have e22 : (Expr.op .add (.load (cbE 6 (chE 1)))
      (.op .mul (.var 14) (.op .add (.var 20) (.const 1)))).val σ3 =
      ((TB1 + i1 * (W1 + 1) : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval]
    rw [v1, tn1, hm3, hm1, l14, l20]
    push_cast; ring
  have s22 : (Expr.op .add (.load (cbE 6 (chE 1)))
      (.op .mul (.var 14) (.op .add (.var 20) (.const 1)))).Safe lim σ3 := by
    simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨⟨cbE_safe hok σ3 r0 r1 6 (by norm_num) _ (chE_safe hok σ3 C r5 hCK 1 (by norm_num))
      _ (chE_val 1 σ3 C r5) (by omega), ?_⟩, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [v1]; have := hcb 6 (by norm_num) (2 * C + 1) (by omega)
      constructor <;> push_cast <;> omega
    · push_cast; omega
    · rw [l20, abs_le]; constructor <;> omega
    · have : (0 : ℤ) ≤ TB1 := by positivity
      have : (0 : ℤ) ≤ W1 := by positivity
      rw [l14, l20, abs_le]; push_cast; constructor <;> linarith
    · have : (0 : ℤ) ≤ TB1 := by positivity
      have : (0 : ℤ) ≤ W1 := by positivity
      rw [v1, tn1, hm3, hm1, l14, l20, abs_le]; push_cast; constructor <;> linarith
  refine Ends.setB s22 (by simp only [Expr.cost, cbE_cost, chE_cost]; omega) ?_
  rw [e22]
  set σ4 := σ3.setv 22 ((TB1 + i1 * (W1 + 1) : ℕ) : ℤ) with hσ4
  have hm4 : σ4.mem = mem := by simp [hσ4, hm3]
  exact tailB_call cx hP0 hP1 hd env hl σ4 hm4 (by simp [hσ4, hσ3, hσ2, hσ1, h6])
    (by simp [hσ4, hσ3, hσ2, hσ1, h7]) (by simp [hσ4, hσ3, hσ2, hσ1, h8])
    (by simp [hσ4, hσ3, hσ2, hσ1, h10]) (by simp [hσ4, hσ3, hσ2, hσ1, h15])
    (by simp [hσ4, hσ3, hσ2, hσ1, h16]) (by simp [hσ4, hσ3, hσ2, hσ1, h17])
    (by simp [hσ4, hσ3, hσ2, hσ1, h18]) (by simp [hσ4, hσ3, hσ2, hσ1, hW0])
    (by simp [hσ4, hσ3, hσ2, hW1])
    (by rw [hσ4, State.setv_loc, Function.update_of_ne (by norm_num), hσ3, State.setv_loc,
      Function.update_self])
    (by rw [hσ4, State.setv_loc, Function.update_self]) hsy hWc htop hrow hZ

def leafPart : Stmt :=
  .ite (.lt (.var 8) (.var 6)) .skip
    (.seq (.set 26 (.op .add (.var 7) (.var 6)))
    (.seq (.set 25 (.load (.var 26)))
     (.ite (.lt (.var 25) (.var 10)) (.store (.var 26) (.var 10)) .skip)))

theorem Gy_leaf (S : Setup n) (γ : ℝ) (C : ℕ) (hl : IsLeaf n C) (xv yv : Fin n → ℕ) (t : ℕ) :
    Gy S γ C xv yv t = if ysize S C yv = t then ((Loc S C xv yv : ℤ) : WithBot ℤ) else ⊥ := by
  unfold Gy; rw [if_pos hl]

theorem leaf_spec {lim : Limits} {P : Program} {d : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (γ : ℝ) (hW : WordOk lim n) (hl : IsLeaf n C) (σ : State) {sy row Wc : ℕ}
    (h6 : σ.loc 6 = sy) (h7 : σ.loc 7 = row) (h8 : σ.loc 8 = Wc) (h10 : σ.loc 10 = Loc S C xv yv)
    (hm : σ.mem = mem) (hsy : sy = ysize S C yv) (hrow : row + Wc < lim.space)
    {Z : ℕ → WithBot ℤ} (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d leafPart σ 30
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔ Gy S γ C xv yv t)) ∧
        ∀ a, (a < row ∨ row + Wc < a) → σ'.mem a = mem a) := by
  have hWl := hW.lin
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hrowZ : ((row + Wc : ℕ) : ℤ) < lim.space := by exact_mod_cast hrow
  push_cast at hrowZ
  unfold leafPart
  refine Ends.mono (Ends.ite' (T := 26) (by simp [Cond.Safe]) ?_ ?_) (by simp [Cond.cost]) (fun _ h => h)
  · intro hc
    simp only [Cond.Holds, Expr.val, h6, h8, Nat.cast_lt] at hc
    refine Ends.skip' ⟨fun t ht => ?_, fun a _ => by rw [hm]⟩
    rw [hm, hZ t ht, Gy_leaf S γ C hl, if_neg (by omega), encM_sup_bot]
  · intro hc
    simp only [Cond.Holds, Expr.val, h6, h8, Nat.cast_lt, not_lt] at hc
    refine Ends.setB (by simp [h7, h6, abs_le]; constructor <;> omega) (by simp) ?_
    refine Ends.setB ⟨trivial, by simp [h7, h6, Limits.Addr]; constructor <;> omega⟩ (by simp) ?_
    have hA : ((row : ℤ) + sy).toNat = row + sy := by omega
    refine Ends.mono (Ends.ite' (T := 15) (by simp [Cond.Safe]) ?_ ?_) (by simp [Cond.cost])
      (fun _ h => h)
    · intro hc2
      simp only [Cond.Holds, Expr.val, State.setv_loc, State.setv_mem, Function.update_apply,
        h6, h7, h10, hm, hA] at hc2
      simp at hc2
      refine Ends.store' trivial trivial ?_ (by simp) ?_
      · simp [h7, h6, Limits.Addr]; constructor <;> omega
      · simp only [State.setm_mem, State.setv_mem, Expr.val, State.setv_loc, Function.update_apply,
          h6, h7, h10, hm, if_true, show (25 : ℕ) ≠ 26 by norm_num, show (10 : ℕ) ≠ 26 by norm_num,
          show (10 : ℕ) ≠ 25 by norm_num, show (26 : ℕ) ≠ 25 by norm_num, if_false, Op.eval, hA]
        refine ⟨fun t ht => ?_, fun a ha => ?_⟩
        · rw [Gy_leaf S γ C hl, ← hsy]
          by_cases hts : sy = t
          · subst hts
            rw [if_pos rfl, if_pos rfl, encM_sup_coe, ← hZ sy ht]
            exact (max_eq_right hc2.le).symm
          · rw [if_neg (by omega), if_neg hts, encM_sup_bot, hZ t ht]
        · rw [if_neg (by omega)]
    · intro hc2
      refine Ends.skip' ⟨fun t ht => ?_, fun a _ => by simp [hm]⟩
      simp only [Cond.Holds, Expr.val, State.setv_loc, State.setv_mem, Function.update_apply,
        h6, h7, h10, hm, hA] at hc2
      simp at hc2
      simp only [State.setv_mem, hm]
      rw [Gy_leaf S γ C hl, ← hsy]
      by_cases hts : sy = t
      · subst hts
        rw [if_pos rfl, encM_sup_coe, ← hZ sy ht]
        exact (max_eq_left hc2).symm
      · rw [if_neg hts, encM_sup_bot, hZ t ht]

def iBot : ℕ := 20

def bodyBot : Stmt :=
  .seq (.call iLoc [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5] 10)
  (.ite (.lt (.op .mul (.const 2) (.var 5)) (.var 1)) (.seq tailA tailB) leafPart)

noncomputable def Tbot (S : Setup n) (b C : ℕ) : ℕ :=
  1000 * (bigLam b + 1) ^ 2 + 200 * ((W S (2 * C) + 1) * (W S (2 * C + 1) + 1))

set_option maxHeartbeats 1000000 in
theorem bot_spec {lim : Limits} {P : Program} {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ}
    {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} (cx : BotCx lim n K b p q d0 S C mem xv yv)
    (hLoc : SpecLocG P) (hH : SpecHornerG P) (hS : P[iSum]? = some bodySum)
    (hP0 : P[iT0]? = some bodyT0) (hP1 : P[iT1]? = some bodyT1) (hd : d + 1 < lim.depth) {top : ℕ}
    (env : CellEnv mem n K b S p q C top) {sy row Wc : ℕ}
    (hsy : sy = ysize S C yv) (hWc : Wc = W S C) (htop : top ≤ row) (hrow : row + Wc < lim.space)
    {Z : ℕ → WithBot ℤ} (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d bodyBot ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (sy : ℤ),
      (row : ℤ), (Wc : ℤ)], mem⟩ (Tbot S b C)
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔ Gy S (gam p q) C xv yv t)) ∧
        ∀ a, (a < row ∨ row + Wc < a) → σ'.mem a = mem a) := by
  obtain ⟨bL, hbL, HL⟩ := hLoc
  have hBL : BL ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (sy : ℤ),
      (row : ℤ), (Wc : ℤ)], mem⟩ n K b p q C sy row Wc := by
    simp [BL, frame]
  have hlam := cx.lam
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hK := hok.hK
  have hC1 := cx.C1
  have hCK := cx.CK
  have hsp := (space_facts hok).2
  have hspZ : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  unfold bodyBot Tbot
  set L := bigLam b + 1 with hL
  set W' := (W S (2 * C) + 1) * (W S (2 * C + 1) + 1) with hW'
  have hL1 : 1 ≤ L := by omega
  have hLL : L ≤ L ^ 2 := by nlinarith
  refine Ends.callG (R := fun m v => v = Loc S C (xChild S C xv yv) (xChild S C xv yv) ∧ m = mem)
    (T₁ := 100 * L ^ 2) (vals := stdArgs n K b p q ++ [(C : ℤ)]) ?_ ?_ hbL (by omega) ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
  · simp [frame, stdArgs]
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; nlinarith
  · refine Ends.mono (HL lim (d + 1) d0 n K b p q S mem C (xChild S C xv yv) hok cx.hb cx.hθ env.sm
      cx.C1 cx.CK env.lown env.lrec env.len0 env.len1
      (fun g hg => ⟨(cx.w_mem g hg).1, Dset_le S _ (cx.w_mem g hg).2.2⟩)) ?_
      (fun σ' h => ⟨h.1, h.2⟩)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  · rintro σ1 hfr ⟨e1, e2⟩
    rw [Loc_xChild S C cx.C1] at e1
    have b1 := BL.keep hBL (by norm_num) hfr
    have b1' := b1
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := b1'
    have hcellK : C < 8 * bigM n := by omega
    refine Ends.mono (Ends.ite' (T := 220 * L + 400 + (150 * W' + 200)) ?_ ?_ ?_) ?_ (fun _ h => h)
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, g5]
      refine ⟨⟨by push_cast; omega, trivial, ?_⟩, trivial⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, g5, g1] at hc
      have hl : ¬ IsLeaf n C := by
        rw [leaf_iff n C hC1 hcellK]; push_cast at hc; omega
      refine Ends.seq' (Ends.mono (tailA_spec cx hS hH (by omega) env hl σ1 b1 e2) le_rfl
        (fun σ2 h => ?_))
      obtain ⟨b2, l10, l13, l14, l15, l16, l17, l18, m2⟩ := h
      exact tailB_spec cx hP0 hP1 hd env hl σ2 b2 m2 (by rw [l10, e1]) l13 l14 l15 l16 l17 l18
        hsy hWc htop hrow hZ
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, g5, g1] at hc
      have hl : IsLeaf n C := by
        rw [leaf_iff n C hC1 hcellK]; push_cast at hc; omega
      exact Ends.mono (leaf_spec (gam p q) hW hl σ1 g6 g7 g8 e1 e2 hsy hrow hZ) (by omega)
        (fun _ h => h)
    · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost]
      omega

end IntervalMaxCutEPTAS.Impl.F5
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def costR : List ℕ → ℕ → ℕ
  | [], T => T + 200
  | c :: cs, T => c * (costR cs T + 200) + 200

theorem costR_le (T : ℕ) : ∀ cs : List ℕ, (∀ c ∈ cs, 1 ≤ c) →
    costR cs T ≤ cs.prod * (T + 400 * (cs.length + 1))
  | [], _ => by simp [costR]
  | c :: cs, h => by
    have hc : 1 ≤ c := h c (by simp)
    have ih := costR_le T cs (fun c' hc' => h c' (by simp [hc']))
    have hp : 1 ≤ cs.prod := List.one_le_prod_of_one_le (fun c' hc' => h c' (by simp [hc']))
    simp only [costR, List.prod_cons, List.length_cons]
    have e1 : c * (costR cs T + 200) ≤ c * (cs.prod * (T + 400 * (cs.length + 1)) + 200) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : 400 * c ≤ c * cs.prod * 400 := by nlinarith
    nlinarith

def FrY (m m' : ℕ → ℤ) (row Wc : ℕ) (Lg : List (Fin n)) : Prop :=
  ∀ a, (a < row ∨ row + Wc < a) → (∀ g ∈ Lg, a ≠ vb n 16 + g ∧ a ≠ vb n 17 + g) → m' a = m a

structure YCx (lim : Limits) (n K b p q d0 : ℕ) (S : Setup n) (C : ℕ) (mem : ℕ → ℤ)
    (xv yv : Fin n → ℕ) (i : ℕ) : Prop where
  ok : Ok lim n K b p q d0
  hb : S.b = b
  hθ : S.θ < 2 * bigM n
  fa : DPFacts S (gam p q)
  sp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space
  C1 : 1 ≤ C
  CK : C < K
  hx : ∀ g ∈ recent S C, mem (vb n 16 + g) = xv g ∧
    mem (vb n 17 + g) = ddig S (gam p q) g (xv g) ∧ xv g ∈ Dset S (gam p q) g
  hy : ∀ g ∈ (ownList S C).take i, mem (vb n 16 + g) = yv g ∧
    mem (vb n 17 + g) = ddig S (gam p q) g (yv g) ∧ yv g ∈ Dset S (gam p q) g

def iY : ℕ := 19

def bodyYL : Stmt :=
  .seq (.set 16 (.op .mul (.var 15) (.var 13)))
  (.seq (.ite (.lt (.var 14) (.var 16)) (.set 16 (.var 14)) .skip)
  (.seq (.store (.op .add (vbE 16) (.var 11)) (.var 16))
  (.seq (.store (.op .add (vbE 17) (.var 11)) (.var 15))
  (.call iY [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .op .add (.var 6) (.const 1),
    .op .add (.var 7) (.var 16), .var 8, .var 9] 17))))

def bodyY : Stmt :=
  .seq (.set 10 (.load (lensE 0)))
  (.ite (.eq (.var 6) (.var 10))
    (.call iBot [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 7, .var 8, .var 9] 11)
    (.seq (.set 11 (.load (.op .add (vbE 18) (.var 6))))
    (.seq (.set 12 (.load (.op .add (vbE 15) (.var 11))))
    (.seq (.set 13 (.load (.op .add (vbE 14) (.var 11))))
    (.seq (.set 14 (.load (.op .add (vbE 13) (.var 11))))
    (forL 15 (.const 0) (.var 12) bodyYL))))))

noncomputable def radY (S : Setup n) (γ : ℝ) (C i : ℕ) : List ℕ :=
  ((ownList S C).drop i).map (fun g => (Dset S γ g).card)

theorem take_drop_disj (L : List (Fin n)) (hL : L.Nodup) (i : ℕ) (g : Fin n) (h1 : g ∈ L.take i) :
    g ∉ L.drop i := by
  intro h2
  have hd := hL
  rw [← List.take_append_drop i L] at hd
  exact (List.nodup_append.1 hd).2.2 _ h1 _ h2 rfl

theorem YCx.bot {lim : Limits} {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cy : YCx lim n K b p q d0 S C mem xv yv (ownList S C).length) :
    BotCx lim n K b p q d0 S C mem xv yv :=
  ⟨cy.ok, cy.hb, cy.hθ, cy.fa, cy.sp, cy.C1, cy.CK, cy.hx, fun g hg => cy.hy g (by
    rw [List.take_length]; exact (mem_sort' _ _).2 hg)⟩

set_option maxHeartbeats 1000000 in
theorem Y_base {lim : Limits} {P : Program} (hB : P[iBot]? = some bodyBot) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0)
    (hP1 : P[iT1]? = some bodyT1) {d K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {mem : ℕ → ℤ}
    {xv yv : Fin n → ℕ} (cy : YCx lim n K b p q d0 S C mem xv yv (ownList S C).length)
    (hd : d + 2 < lim.depth) {top : ℕ} (env : CellEnv mem n K b S p q C top) {sy row Wc : ℕ}
    (hsy : sy = (((ownList S C).take (ownList S C).length).map yv).sum) (hWc : Wc = W S C)
    (htop : top ≤ row) (hrow : row + Wc < lim.space)
    {Z : ℕ → WithBot ℤ} (hZ : ∀ t ≤ Wc, mem (row + t) = encM (Z t)) :
    Ends lim P d bodyY ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ),
      ((ownList S C).length : ℤ), (sy : ℤ), (row : ℤ), (Wc : ℤ)], mem⟩
      (costR (radY S (gam p q) C (ownList S C).length) (Tbot S b C))
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔
          (Ypre S (gam p q) C (ownList S C).length yv).sup (fun y => Gy S (gam p q) C xv y t))) ∧
        FrY mem σ'.mem row Wc ((ownList S C).drop (ownList S C).length)) := by
  have cx := cy.bot
  have hok := cy.ok
  have hsp := (space_facts hok).2
  have hl0 := lensE_val (n := n) 0 ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ),
      ((ownList S C).length : ℤ), (sy : ℤ), (row : ℤ), (Wc : ℤ)], mem⟩ K b
    (by simp [frame]) (by simp [frame]) (by simp [frame])
  have hs0 := lensE_safe hok ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ),
      ((ownList S C).length : ℤ), (sy : ℤ), (row : ℤ), (Wc : ℤ)], mem⟩
    (by simp [frame]) (by simp [frame]) (by simp [frame]) 0 (by norm_num)
  have hlen := env.len0
  simp only [radY, List.drop_length, List.map_nil, costR]
  unfold bodyY
  refine Ends.setB ⟨hs0, by rw [hl0]; unfold Limits.Addr lensB upB; constructor <;> push_cast <;> omega⟩
    (by simp) ?_
  refine Ends.iteL (by simp [Cond.Safe]) (by simp [Cond.cost]) ?_ ?_
  · intro _
    have hys : sy = ysize S C yv := by rw [hsy, List.take_length, ysize_eq]
    refine Ends.callGL (R := fun m _ => (∀ t ≤ Wc, m (row + t) = encM (Z t ⊔ Gy S (gam p q) C xv yv t)) ∧
        ∀ a, (a < row ∨ row + Wc < a) → m a = mem a)
      (T₁ := Tbot S b C)
      (vals := [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (sy : ℤ), (row : ℤ), (Wc : ℤ)])
      ?_ ?_ hB (by omega) ?_ ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
    · simp [frame]
    · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost,
        lensE_cost]
      omega
    · exact Ends.mono (bot_spec cx hLoc hH hS hP0 hP1 (by omega) env hys hWc htop hrow hZ) le_rfl
        (fun σ' h => h)
    · rintro σ'' - ⟨e1, e2⟩
      refine ⟨fun t ht => ?_, fun a ha _ => e2 a ha⟩
      rw [e1 t ht, Ypre_full_sup S (gam p q) C xv yv (fun g hg => (cx.hy g hg).2.2) t]
  · intro hc
    exfalso; apply hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self]
    rw [Function.update_of_ne (by norm_num)]
    simp only [State.setv_mem, hl0]
    simp [frame, hlen]

theorem delta_le_n (S : Setup n) (γ : ℝ) (hγ : γ ≤ 1) (g : Fin n) : delta S γ g ≤ n + 1 := by
  unfold delta
  apply max_le (by omega)
  have h1 : ⌊γ * (gsize S g : ℝ)⌋₊ ≤ gsize S g := Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ gsize S g := by positivity
    nlinarith)
  have := gsize_le S g; omega

theorem card_le_n2 (S : Setup n) (γ : ℝ) (g : Fin n) : (Dset S γ g).card ≤ n + 2 := by
  rw [card_Dset]
  have := Nat.div_le_self (gsize S g) (delta S γ g)
  have := gsize_le S g
  split_ifs <;> omega

theorem vaE_val (j x : ℕ) (σ : State) (h0 : σ.loc 0 = n) (a : ℕ) (hx : σ.loc x = a) :
    (Expr.op .add (vbE j) (.var x)).val σ = ((vb n j + a : ℕ) : ℤ) := by
  simp only [Expr.val, Op.eval, vbE_val j σ h0, hx]; push_cast; ring

theorem vaE_safe {lim : Limits} {K b p q d : ℕ} (hok : Ok lim n K b p q d) (σ : State)
    (h0 : σ.loc 0 = n) (j : ℕ) (hj : j ≤ 26) (x a : ℕ) (hx : σ.loc x = a) (ha : a ≤ n) :
    (Expr.op .add (vbE j) (.var x)).Safe lim σ ∧ lim.Addr ((Expr.op .add (vbE j) (.var x)).val σ) := by
  have hW := (wordOk_of_ok hok).lin
  obtain ⟨hK, hsp⟩ := space_facts hok
  have hsp' : ((3 + 29 * n + 8 * K + 2 * b + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hsp'
  have hv : vb n j + a < lim.space := by
    have : j * n ≤ 26 * n := Nat.mul_le_mul_right _ hj
    unfold vb; omega
  have hvZ : ((vb n j + a : ℕ) : ℤ) < lim.space := by exact_mod_cast hv
  refine ⟨⟨vbE_safe hok σ h0 j hj, trivial, ?_⟩, ?_⟩
  · have := vaE_val j x σ h0 a hx
    rw [show Op.add.eval (Expr.val σ (vbE j)) (Expr.val σ (Expr.var x)) =
      (Expr.op .add (vbE j) (.var x)).val σ from rfl, this, abs_le]; constructor <;> omega
  · rw [vaE_val j x σ h0 a hx]; unfold Limits.Addr; constructor <;> omega

theorem sum_take_le (L : List (Fin n)) (i : ℕ) (y : Fin n → ℕ) (h : ∀ g ∈ L.take i, y g ≤ n)
    (hL : L.length ≤ n) : ((L.take i).map y).sum ≤ n * n := by
  have := List.sum_le_card_nsmul ((L.take i).map y) n (by
    intro x hx; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx; exact h g hg)
  simp only [List.length_map, List.length_take, smul_eq_mul] at this
  have : min i L.length * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem a16_ne_a17 (g g' : Fin n) : vb n 16 + (g : ℕ) ≠ vb n 17 + (g' : ℕ) := by
  have := g.isLt; unfold vb; intro h; omega

theorem a16_inj {g g' : Fin n} (h : vb n 16 + (g : ℕ) = vb n 16 + (g' : ℕ)) : g = g' :=
  Fin.ext (by omega)

theorem a17_inj {g g' : Fin n} (h : vb n 17 + (g : ℕ) = vb n 17 + (g' : ℕ)) : g = g' :=
  Fin.ext (by omega)

theorem a17_lt (K b : ℕ) (g : Fin n) : vb n 17 + (g : ℕ) < tbl0 n K b := by
  have := g.isLt; unfold vb tbl0 upB; omega

theorem a16_lt (K b : ℕ) (g : Fin n) : vb n 16 + (g : ℕ) < tbl0 n K b := by
  have := g.isLt; unfold vb tbl0 upB; omega

theorem FrY.trans {m0 m1 m2 : ℕ → ℤ} {row Wc : ℕ} {L1 L2 : List (Fin n)}
    (h1 : FrY m0 m1 row Wc L1) (h2 : FrY m1 m2 row Wc L2) (hsub : ∀ g ∈ L2, g ∈ L1) :
    FrY m0 m2 row Wc L1 := fun a ha hL =>
  (h2 a ha (fun g hg => hL g (hsub g hg))).trans (h1 a ha hL)

theorem FrY.upd {m0 m : ℕ → ℤ} {row Wc : ℕ} {L : List (Fin n)} (h : FrY m0 m row Wc L)
    {g : Fin n} (hg : g ∈ L) (v w : ℤ) :
    FrY m0 (Function.update (Function.update m (vb n 16 + g) v) (vb n 17 + g) w) row Wc L :=
  fun a ha hL => by
    obtain ⟨h1, h2⟩ := hL g hg
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
    exact h a ha hL

theorem FrY.env {mem m : ℕ → ℤ} {K b p q C top row Wc : ℕ} {S : Setup n} {L : List (Fin n)}
    (h : FrY mem m row Wc L) (env : CellEnv mem n K b S p q C top) (hK : K = 8 * bigM n)
    (hC : 1 ≤ C) (hCK : C < K) (htb : tbl0 n K b ≤ top) (htop : top ≤ row) :
    CellEnv m n K b S p q C top := by
  refine CellEnv.mono env hK hC hCK htb (fun a ha => h a (Or.inl (by
    rcases ha with ha | ha
    · have : vb n 16 < tbl0 n K b := by unfold vb tbl0 upB; omega
      omega
    · omega)) (fun g _ => ⟨?_, ?_⟩))
  · have := g.isLt
    rcases ha with ha | ha
    · omega
    · unfold vb at ha ⊢; intro h; nlinarith
  · have := g.isLt
    rcases ha with ha | ha
    · unfold vb at ha ⊢; omega
    · unfold vb at ha ⊢; intro h; nlinarith

theorem FrY.val {mem m : ℕ → ℤ} {K b top row Wc : ℕ} {L : List (Fin n)}
    (h : FrY mem m row Wc L) (htb : tbl0 n K b ≤ top) (htop : top ≤ row) {g : Fin n}
    (hg : g ∉ L) : m (vb n 16 + g) = mem (vb n 16 + g) ∧ m (vb n 17 + g) = mem (vb n 17 + g) := by
  have h16 := a16_lt K b g
  have h17 := a17_lt K b g
  refine ⟨h _ (Or.inl (by omega)) (fun g' hg' => ⟨fun e => hg (a16_inj e ▸ hg'), a16_ne_a17 _ _⟩),
    h _ (Or.inl (by omega)) (fun g' hg' => ⟨fun e => (a16_ne_a17 _ _ e.symm), fun e => hg (a17_inj e ▸ hg')⟩)⟩

def YSpec (lim : Limits) (P : Program) (d K b p q d0 : ℕ) (S : Setup n) (C i top row Wc : ℕ)
    (xv : Fin n → ℕ) : Prop :=
  ∀ (mem : ℕ → ℤ) (yv : Fin n → ℕ) (sy : ℕ) (Z : ℕ → WithBot ℤ),
    YCx lim n K b p q d0 S C mem xv yv i → CellEnv mem n K b S p q C top →
    sy = (((ownList S C).take i).map yv).sum →
    (∀ t ≤ Wc, mem (row + t) = encM (Z t)) →
    Ends lim P d bodyY ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (i : ℤ),
      (sy : ℤ), (row : ℤ), (Wc : ℤ)], mem⟩
      (costR (radY S (gam p q) C i) (Tbot S b C))
      (fun σ' => (∀ t ≤ Wc, σ'.mem (row + t) = encM (Z t ⊔
          (Ypre S (gam p q) C i yv).sup (fun y => Gy S (gam p q) C xv y t))) ∧
        FrY mem σ'.mem row Wc ((ownList S C).drop i))

noncomputable def rowsY (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (ownList S C).length)
    (xv yv : Fin n → ℕ) (Z : ℕ → WithBot ℤ) (j t : ℕ) : WithBot ℤ :=
  Z t ⊔ (Finset.range j).sup (fun dd => (Ypre S γ C (i + 1)
    (Function.update yv ((ownList S C)[i]) (dval S γ ((ownList S C)[i]) dd))).sup
      (fun y => Gy S γ C xv y t))

set_option maxHeartbeats 1000000 in
theorem Y_rest {lim : Limits} {P : Program} (hY : P[iY]? = some bodyY) {d K b p q d0 : ℕ}
    {S : Setup n} {C : ℕ} {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} {i : ℕ}
    (cy : YCx lim n K b p q d0 S C mem xv yv i) (hi : i < (ownList S C).length)
    (hd : d < lim.depth) {top : ℕ} (env : CellEnv mem n K b S p q C top) {sy row Wc : ℕ}
    (hsy : sy = (((ownList S C).take i).map yv).sum) (htb : tbl0 n K b ≤ top) (htop : top ≤ row)
    {Z : ℕ → WithBot ℤ} (IH : YSpec lim P (d + 1) K b p q d0 S C (i + 1) top row Wc xv)
    (j : ℕ) (hj : j < (Dset S (gam p q) ((ownList S C)[i])).card) (σ : State)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p) (h4 : σ.loc 4 = q)
    (h5 : σ.loc 5 = C) (h6 : σ.loc 6 = i) (h7 : σ.loc 7 = sy) (h8 : σ.loc 8 = row)
    (h9 : σ.loc 9 = Wc) (h11 : σ.loc 11 = ((ownList S C)[i] : ℕ)) (h15 : σ.loc 15 = j)
    (h16 : σ.loc 16 = dval S (gam p q) ((ownList S C)[i]) j)
    (hfr : FrY mem σ.mem row Wc ((ownList S C).drop i))
    (hrw : ∀ t ≤ Wc, σ.mem (row + t) = encM (rowsY S (gam p q) C i hi xv yv Z j t)) :
    Ends lim P d (.seq (.store (.op .add (vbE 16) (.var 11)) (.var 16))
      (.seq (.store (.op .add (vbE 17) (.var 11)) (.var 15))
      (.call iY [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .op .add (.var 6) (.const 1),
        .op .add (.var 7) (.var 16), .var 8, .var 9] 17))) σ
      (costR (radY S (gam p q) C (i + 1)) (Tbot S b C) + 36)
      (fun σ' => (∀ x, x ≠ 17 → σ'.loc x = σ.loc x) ∧ FrY mem σ'.mem row Wc ((ownList S C).drop i) ∧
        ∀ t ≤ Wc, σ'.mem (row + t) = encM (rowsY S (gam p q) C i hi xv yv Z (j + 1) t)) := by
  set L := ownList S C with hL
  set g := L[i] with hg
  set γ := gam p q with hγ
  set dv := dval S γ g j with hdv
  have hgown : g ∈ own S C := (mem_sort' _ _).1 (List.getElem_mem hi)
  have hgdrop : g ∈ L.drop i := by
    have : (L.drop i)[0]'(by simp; omega) = g := by simp [hg]
    exact this ▸ List.getElem_mem _
  have hnd : L.Nodup := nodup_sort' _
  have hok := cy.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hWnn := hW.nn
  have hgn : (g : ℕ) ≤ n := g.isLt.le
  have hdvn : dv ≤ n := (dval_le S γ g j).trans (gsize_le S g)
  have hsyn : sy ≤ n * n := by
    rw [hsy]; apply sum_take_le L i yv _ (by rw [hL]; exact len_le_n _)
    intro g' hg'; exact (Dset_le S γ (cy.hy g' hg').2.2).trans (gsize_le S g')
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  obtain ⟨sa1, sa2⟩ := vaE_safe hok σ h0 16 (by norm_num) 11 g h11 hgn
  refine Ends.storeB sa1 trivial sa2 (by simp) ?_
  rw [vaE_val 16 11 σ h0 g h11, tn1]
  set σ1 := σ.setm (vb n 16 + g) ((Expr.var 16).val σ) with hσ1
  have q0 : σ1.loc 0 = n := by simp [hσ1, h0]
  have q11 : σ1.loc 11 = g := by simp [hσ1, h11]
  obtain ⟨sb1, sb2⟩ := vaE_safe hok σ1 q0 17 (by norm_num) 11 g q11 hgn
  refine Ends.storeB sb1 trivial sb2 (by simp) ?_
  rw [vaE_val 17 11 σ1 q0 g q11, tn1]
  set σ2 := σ1.setm (vb n 17 + g) ((Expr.var 15).val σ1) with hσ2
  have hm2 : σ2.mem = Function.update (Function.update σ.mem (vb n 16 + g) dv) (vb n 17 + g) j := by
    simp [hσ2, hσ1, h16, h15, hdv]
  have hl2 : ∀ x, σ2.loc x = σ.loc x := by intro x; simp [hσ2, hσ1]
  set yv' := Function.update yv g dv with hyv'
  have hfr2 : FrY mem σ2.mem row Wc (L.drop i) := by rw [hm2]; exact FrY.upd hfr hgdrop _ _
  have hK := hok.hK
  have env2 : CellEnv σ2.mem n K b S p q C top :=
    FrY.env hfr2 env hK cy.C1 cy.CK htb htop
  have htake : L.take (i + 1) = L.take i ++ [g] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have hnot : g ∉ L.take i := fun h => take_drop_disj L hnd i g h hgdrop
  have cy2 : YCx lim n K b p q d0 S C σ2.mem xv yv' (i + 1) := by
    refine ⟨hok, cy.hb, cy.hθ, cy.fa, cy.sp, cy.C1, cy.CK, fun g' hg' => ?_, fun g' hg' => ?_⟩
    · have hne : g' ≠ g := fun e => not_own_of_recent S cy.C1 hg' (e ▸ hgown)
      have hnd' : g' ∉ L.drop i := fun h => not_own_of_recent S cy.C1 hg'
        ((mem_sort' _ _).1 (List.mem_of_mem_drop h))
      obtain ⟨e1, e2⟩ := FrY.val hfr2 htb htop hnd'
      rw [e1, e2]; exact cy.hx g' hg'
    · rw [htake, List.mem_append, List.mem_singleton] at hg'
      rcases hg' with hg' | rfl
      · have hne : g' ≠ g := fun e => hnot (e ▸ hg')
        have hnd' : g' ∉ L.drop i := fun h => take_drop_disj L hnd i g' hg' h
        obtain ⟨e1, e2⟩ := FrY.val hfr2 htb htop hnd'
        rw [e1, e2, hyv', Function.update_of_ne hne]; exact cy.hy g' hg'
      · rw [hm2, hyv', Function.update_self, Function.update_self,
          Function.update_of_ne (a16_ne_a17 _ _), Function.update_self]
        refine ⟨rfl, ?_, dval_mem S γ _ j⟩
        rw [ddig_dval S γ hj]
  have hsy2 : sy + dv = ((L.take (i + 1)).map yv').sum := by
    rw [htake, List.map_append, List.sum_append, hsy]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hyv',
      Function.update_self]
    congr 2
    apply List.map_congr_left
    intro g' hg'; rw [Function.update_of_ne (fun (e : g' = g) => hnot (e ▸ hg'))]
  have hrw2 : ∀ t ≤ Wc, σ2.mem (row + t) = encM (rowsY S γ C i hi xv yv Z j t) := by
    intro t ht
    rw [hm2, Function.update_of_ne, Function.update_of_ne, hrw t ht]
    · have := a16_lt K b g; omega
    · have := a17_lt K b g; omega
  have hin : i ≤ n := by have h := len_le_n (own S C); change L.length ≤ n at h; omega
  have hsyZ : ((sy : ℕ) : ℤ) ≤ (n : ℤ) * n := by exact_mod_cast hsyn
  have hdvZ : ((dv : ℕ) : ℤ) ≤ n := by exact_mod_cast hdvn
  refine Ends.callGL (R := fun m _ => (∀ t ≤ Wc, m (row + t) = encM (rowsY S γ C i hi xv yv Z j t ⊔
      (Ypre S γ C (i + 1) yv').sup (fun y => Gy S γ C xv y t))) ∧ FrY σ2.mem m row Wc (L.drop (i + 1)))
    (T₁ := costR (radY S γ C (i + 1)) (Tbot S b C))
    (vals := [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), ((i + 1 : ℕ) : ℤ),
      ((sy + dv : ℕ) : ℤ), (row : ℤ), (Wc : ℤ)]) ?_ ?_ hY hd ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact trivial | skip
    · simp only [Expr.Safe, Expr.val, Op.eval, hl2, h6]
      refine ⟨trivial, by push_cast; omega, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp only [Expr.Safe, Expr.val, Op.eval, hl2, h7, h16]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> linarith
  · simp [hl2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h16, hdv]
  · simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]; omega
  · exact Ends.mono (IH σ2.mem yv' (sy + dv) (rowsY S γ C i hi xv yv Z j) cy2 env2 hsy2 hrw2)
      le_rfl (fun σ' h => h)
  · rintro σ'' hfr'' ⟨e1, e2⟩
    refine ⟨fun x hx => (hfr'' x hx).trans (hl2 x), hfr2.trans e2 (fun g' hg' => ?_), fun t ht => ?_⟩
    · rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ hg'
    · rw [e1 t ht]
      unfold rowsY
      rw [sup_range_succ', upd_comm]

theorem load_val (e : Expr) (σ : State) : (Expr.load e).val σ = σ.mem (e.val σ).toNat := rfl

theorem radY_cons (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (ownList S C).length) :
    radY S γ C i = (Dset S γ ((ownList S C)[i])).card :: radY S γ C (i + 1) := by
  unfold radY; rw [List.drop_eq_getElem_cons hi]; rfl

theorem rowsY_zero (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (ownList S C).length)
    (xv yv : Fin n → ℕ) (Z : ℕ → WithBot ℤ) (t : ℕ) : rowsY S γ C i hi xv yv Z 0 t = Z t := by
  simp [rowsY]

theorem rowsY_card (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (ownList S C).length)
    (xv yv : Fin n → ℕ) (Z : ℕ → WithBot ℤ) (t : ℕ) :
    rowsY S γ C i hi xv yv Z (Dset S γ ((ownList S C)[i])).card t =
      Z t ⊔ (Ypre S γ C i yv).sup (fun y => Gy S γ C xv y t) := by
  unfold rowsY; rw [Ypre_succ S γ C i yv hi, Finset.sup_biUnion]

def IYv (S : Setup n) (C i : ℕ) (hi : i < (ownList S C).length) (K b p q sy row Wc : ℕ)
    (mem : ℕ → ℤ) (xv yv : Fin n → ℕ) (Z : ℕ → WithBot ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧
    σ.loc 5 = C ∧ σ.loc 6 = i ∧ σ.loc 7 = sy ∧ σ.loc 8 = row ∧ σ.loc 9 = Wc ∧
    σ.loc 11 = (((ownList S C)[i] : Fin n) : ℕ) ∧
    σ.loc 12 = (Dset S (gam p q) ((ownList S C)[i])).card ∧
    σ.loc 13 = delta S (gam p q) ((ownList S C)[i]) ∧
    σ.loc 14 = gsize S ((ownList S C)[i]) ∧
    σ.loc 15 = j ∧ FrY mem σ.mem row Wc ((ownList S C).drop i) ∧
    ∀ t ≤ Wc, σ.mem (row + t) = encM (rowsY S (gam p q) C i hi xv yv Z j t)

set_option maxHeartbeats 1000000 in
theorem Y_body {lim : Limits} {P : Program} (hY : P[iY]? = some bodyY) {d K b p q d0 : ℕ}
    {S : Setup n} {C : ℕ} {mem : ℕ → ℤ} {xv yv : Fin n → ℕ} {i : ℕ}
    (cy : YCx lim n K b p q d0 S C mem xv yv i) (hi : i < (ownList S C).length)
    (hd : d < lim.depth) {top : ℕ} (env : CellEnv mem n K b S p q C top) {sy row Wc : ℕ}
    (hsy : sy = (((ownList S C).take i).map yv).sum) (htb : tbl0 n K b ≤ top) (htop : top ≤ row)
    {Z : ℕ → WithBot ℤ} (IH : YSpec lim P (d + 1) K b p q d0 S C (i + 1) top row Wc xv)
    (j : ℕ) (hj : j < (Dset S (gam p q) ((ownList S C)[i])).card) (σ : State)
    (hI : IYv S C i hi K b p q sy row Wc mem xv yv Z j σ) :
    Ends lim P d bodyYL σ (costR (radY S (gam p q) C (i + 1)) (Tbot S b C) + 50)
      (fun σ' => σ'.loc 15 = j ∧
        IYv S C i hi K b p q sy row Wc mem xv yv Z (j + 1) (σ'.setv 15 ((j + 1 : ℕ) : ℤ))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, hfr, hrw⟩ := hI
  set γ := gam p q with hγ
  set g := (ownList S C)[i] with hg
  set cR := costR (radY S γ C (i + 1)) (Tbot S b C) with hcR
  have hok := cy.ok
  have hW := wordOk_of_ok hok
  have hW2 := hW.p2
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hcard := card_le_n2 S γ g
  have hγ1 : γ ≤ 1 := (gam_pos p q hok.hp hok.hpq).2.le
  have hdl := delta_le_n S γ hγ1 g
  have hjn : j ≤ n + 1 := by omega
  have hdlZ : ((delta S γ g : ℕ) : ℤ) ≤ n + 1 := by exact_mod_cast hdl
  have hjZ : ((j : ℕ) : ℤ) ≤ n + 1 := by exact_mod_cast hjn
  have hprod : ((j : ℕ) : ℤ) * ((delta S γ g : ℕ) : ℤ) ≤ ((n : ℤ) + 1) * ((n : ℤ) + 1) :=
    mul_le_mul hjZ hdlZ (by positivity) (by positivity)
  have hpos : (0 : ℤ) ≤ ((j : ℕ) : ℤ) * ((delta S γ g : ℕ) : ℤ) := by positivity
  have hsq : ((n : ℤ) + 1) * ((n : ℤ) + 1) = ((n : ℤ) + 1) ^ 2 := by ring
  have fin : ∀ σs : State, (∀ x, x ≠ 16 → σs.loc x = σ.loc x) →
      σs.loc 16 = dval S γ g j → σs.mem = σ.mem →
      Ends lim P d (.seq (.store (.op .add (vbE 16) (.var 11)) (.var 16))
        (.seq (.store (.op .add (vbE 17) (.var 11)) (.var 15))
        (.call iY [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .op .add (.var 6) (.const 1),
          .op .add (.var 7) (.var 16), .var 8, .var 9] 17))) σs (cR + 36)
      (fun σ' => σ'.loc 15 = j ∧
        IYv S C i hi K b p q sy row Wc mem xv yv Z (j + 1) (σ'.setv 15 ((j + 1 : ℕ) : ℤ))) := by
    intro σs hl hs16 hsm
    have r : ∀ x, x ≠ 16 → ∀ v : ℤ, σ.loc x = v → σs.loc x = v := fun x hx v hv =>
      (hl x hx).trans hv
    refine Ends.mono (Y_rest hY cy hi hd env hsy htb htop IH j hj σs (r 0 (by norm_num) _ h0)
      (r 1 (by norm_num) _ h1) (r 2 (by norm_num) _ h2) (r 3 (by norm_num) _ h3)
      (r 4 (by norm_num) _ h4) (r 5 (by norm_num) _ h5) (r 6 (by norm_num) _ h6)
      (r 7 (by norm_num) _ h7) (r 8 (by norm_num) _ h8) (r 9 (by norm_num) _ h9)
      (r 11 (by norm_num) _ h11) (r 15 (by norm_num) _ h15) hs16 (by rw [hsm]; exact hfr)
      (by rw [hsm]; exact hrw)) le_rfl ?_
    rintro σ' ⟨hl', hfr', hrw'⟩
    have u : ∀ x, x ≠ 16 → x ≠ 17 → σ'.loc x = σ.loc x := fun x h1 h2 =>
      (hl' x h2).trans (hl x h1)
    refine ⟨(u 15 (by norm_num) (by norm_num)).trans h15, ?_⟩
    simp only [IYv, State.setv_loc, State.setv_mem]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, hfr', hrw'⟩
    all_goals (rw [Function.update_of_ne (by norm_num), u _ (by norm_num) (by norm_num)]; assumption)
  unfold bodyYL
  refine Ends.setB ⟨trivial, trivial, ?_⟩ (by simp) ?_
  · simp only [Expr.val, Op.eval, h15, h13]
    rw [abs_le]; constructor <;> linarith
  refine Ends.iteB (by simp [Cond.Safe]) (by simp [Cond.cost]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (14 : ℕ) ≠ 16 by norm_num), h14, h15, h13] at hc
    refine Ends.setB trivial (by simp) ?_
    refine Ends.mono (fin _ (fun x hx => by simp [Function.update_of_ne hx]) ?_ (by simp))
      (by simp) (fun _ h => h)
    simp only [State.setv_loc, Function.update_self, Expr.val]
    rw [Function.update_of_ne (by norm_num), h14]
    unfold dval
    rw [min_eq_right (by exact_mod_cast hc.le)]
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (14 : ℕ) ≠ 16 by norm_num), h14, h15, h13, not_lt] at hc
    refine Ends.skipB ?_
    refine Ends.mono (fin _ (fun x hx => by simp [Function.update_of_ne hx]) ?_ (by simp))
      (by simp) (fun _ h => h)
    simp only [State.setv_loc, Function.update_self, Expr.val, Op.eval, h15, h13]
    unfold dval
    rw [min_eq_left (by exact_mod_cast hc)]
    push_cast; ring

set_option maxHeartbeats 1000000 in
theorem Y_step {lim : Limits} {P : Program} (hY : P[iY]? = some bodyY) {d K b p q d0 : ℕ}
    {S : Setup n} {C : ℕ} {xv : Fin n → ℕ} {i top row Wc : ℕ}
    (hi : i < (ownList S C).length) (hd : d < lim.depth) (htb : tbl0 n K b ≤ top)
    (htop : top ≤ row) (IH : YSpec lim P (d + 1) K b p q d0 S C (i + 1) top row Wc xv) :
    YSpec lim P d K b p q d0 S C i top row Wc xv := by
  intro mem yv sy Z cy env hsy hZ
  set L := ownList S C with hL
  set g := L[i] with hg
  set γ := gam p q with hγ
  have hgown : g ∈ own S C := (mem_sort' _ _).1 (List.getElem_mem hi)
  have hgG : g ∈ groups S := own_sub S C hgown
  have hok := cy.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hW2 := hW.p2
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hgn : (g : ℕ) ≤ n := g.isLt.le
  have hin : i ≤ n := by have h := len_le_n (own S C); change L.length ≤ n at h; omega
  have hcard := card_le_n2 S γ g
  have hγ1 : γ ≤ 1 := (gam_pos p q hok.hp hok.hpq).2.le
  have hdl := delta_le_n S γ hγ1 g
  have hgs := gsize_le S g
  rw [radY_cons S γ C i hi]
  simp only [costR]
  set cR := costR (radY S γ C (i + 1)) (Tbot S b C) with hcR
  set cd := (Dset S γ g).card with hcd
  set σ0 : State := ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (i : ℤ),
      (sy : ℤ), (row : ℤ), (Wc : ℤ)], mem⟩ with hσ0
  have f0 : σ0.loc 0 = n := by simp [hσ0, frame]
  have f1 : σ0.loc 1 = K := by simp [hσ0, frame]
  have f2 : σ0.loc 2 = b := by simp [hσ0, frame]
  have f6 : σ0.loc 6 = i := by simp [hσ0, frame]
  have hl0 := lensE_val (n := n) 0 σ0 K b f0 f1 f2
  have hs0 := lensE_safe hok σ0 f0 f1 f2 0 (by norm_num)
  have hsp := (space_facts hok).2
  unfold bodyY
  refine Ends.setB ⟨hs0, by rw [hl0]; unfold Limits.Addr lensB upB; constructor <;> push_cast <;> omega⟩
    (by simp) ?_
  refine Ends.iteL (by simp [Cond.Safe]) (by simp [Cond.cost]) ?_ ?_
  · intro hc; exfalso
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self, State.setv_mem, hl0] at hc
    rw [Function.update_of_ne (by norm_num), f6] at hc
    simp only [Nat.cast_zero, add_zero, hσ0] at hc
    rw [tn1, env.len0] at hc
    have : i = L.length := by exact_mod_cast hc
    omega
  · intro _
    set σ1 := σ0.setv 10 ((Expr.load (lensE 0)).val σ0) with hσ1
    have l1 : ∀ x, x ≠ 10 → σ1.loc x = σ0.loc x := fun x hx => by simp [hσ1, hx]
    have m1 : σ1.mem = mem := by simp [hσ1, hσ0]
    have g0 : σ1.loc 0 = n := by rw [l1 0 (by norm_num), f0]
    have g6 : σ1.loc 6 = i := by rw [l1 6 (by norm_num), f6]

    obtain ⟨a11, b11⟩ := vaE_safe hok σ1 g0 18 (by norm_num) 6 i g6 hin
    have v11 : (Expr.load (.op .add (vbE 18) (.var 6))).val σ1 = ((g : ℕ) : ℤ) := by
      rw [load_val, vaE_val 18 6 σ1 g0 i g6, tn1, m1]; exact env.lown i hi
    refine Ends.setB ⟨a11, b11⟩ (by simp) ?_
    rw [v11]
    set σ2 := σ1.setv 11 ((g : ℕ) : ℤ) with hσ2
    have m2 : σ2.mem = mem := by simp [hσ2, m1]
    have k0 : σ2.loc 0 = n := by simp [hσ2, g0]
    have k11 : σ2.loc 11 = g := by simp [hσ2]

    obtain ⟨a12, b12⟩ := vaE_safe hok σ2 k0 15 (by norm_num) 11 g k11 hgn
    have v12 : (Expr.load (.op .add (vbE 15) (.var 11))).val σ2 = ((cd : ℕ) : ℤ) := by
      rw [load_val, vaE_val 15 11 σ2 k0 g k11, tn1, m2]; exact env.sm.crd g hgG
    refine Ends.setB ⟨a12, b12⟩ (by simp) ?_
    rw [v12]
    set σ3 := σ2.setv 12 ((cd : ℕ) : ℤ) with hσ3
    have m3 : σ3.mem = mem := by simp [hσ3, m2]
    have j0 : σ3.loc 0 = n := by simp [hσ3, k0]
    have j11 : σ3.loc 11 = g := by simp [hσ3, k11]

    obtain ⟨a13, b13⟩ := vaE_safe hok σ3 j0 14 (by norm_num) 11 g j11 hgn
    have v13 : (Expr.load (.op .add (vbE 14) (.var 11))).val σ3 = ((delta S γ g : ℕ) : ℤ) := by
      rw [load_val, vaE_val 14 11 σ3 j0 g j11, tn1, m3]; exact env.sm.dlt g hgG
    refine Ends.setB ⟨a13, b13⟩ (by simp) ?_
    rw [v13]
    set σ4 := σ3.setv 13 ((delta S γ g : ℕ) : ℤ) with hσ4
    have m4 : σ4.mem = mem := by simp [hσ4, m3]
    have i0 : σ4.loc 0 = n := by simp [hσ4, j0]
    have i11 : σ4.loc 11 = g := by simp [hσ4, j11]

    obtain ⟨a14, b14⟩ := vaE_safe hok σ4 i0 13 (by norm_num) 11 g i11 hgn
    have v14 : (Expr.load (.op .add (vbE 13) (.var 11))).val σ4 = ((gsize S g : ℕ) : ℤ) := by
      rw [load_val, vaE_val 13 11 σ4 i0 g i11, tn1, m4]; exact env.sm.gsz g (groups_notRej hgG)
    refine Ends.setB ⟨a14, b14⟩ (by simp) ?_
    rw [v14]
    set σ5 := σ4.setv 14 ((gsize S g : ℕ) : ℤ) with hσ5
    have m5 : σ5.mem = mem := by simp [hσ5, m4]
    have hloc5 : ∀ x, x ≤ 9 → σ5.loc x = σ0.loc x := by
      intro x hx
      simp only [hσ5, hσ4, hσ3, hσ2, State.setv_loc]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), l1 x (by omega)]
    have hsyn : sy ≤ n * n := by
      rw [hsy]; apply sum_take_le L i yv _ (by rw [hL]; exact len_le_n _)
      intro g' hg'; exact (Dset_le S γ (cy.hy g' hg').2.2).trans (gsize_le S g')
    have hcdZ : ((cd : ℕ) : ℤ) ≤ n + 2 := by exact_mod_cast hcard
    refine Ends.forL' 0 cd (cR + 50)
      (fun j σ => IYv S C i hi K b p q sy row Wc mem xv yv Z j σ)
      (by simp; omega) (by simp) (Nat.zero_le _) (by push_cast; omega) ?_ ?_ ?_ ?_ ?_
    · have e09 : ∀ x, x ≤ 9 → (σ5.setv 15 ((0 : ℕ) : ℤ)).loc x = σ0.loc x := by
        intro x hx; simp only [State.setv_loc]
        rw [Function.update_of_ne (by omega), hloc5 x hx]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hσ5, hσ4, hσ3, hσ2] <;> rfl,
        by simp [hσ5, hσ4, hσ3] <;> rfl, by simp [hσ5, hσ4] <;> rfl, by simp [hσ5] <;> rfl, by simp,
        fun a _ _ => by simp [m5], fun t ht => by simp [m5, rowsY_zero, hZ t ht]⟩
      all_goals (rw [e09 _ (by norm_num)]; simp [hσ0, frame])
    · rintro j σ - hj ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, h15, -⟩
      exact ⟨h15, trivial, by simp [h12] <;> rfl⟩
    · rintro j σ - hj hI
      exact Y_body hY cy hi hd env hsy htb htop IH j hj σ hI
    · simp only [Expr.cost, forOv, lensE_cost, vbE_cost, Cond.cost, Nat.sub_zero]
      have := Nat.mul_le_mul_left cd (show 1 + 7 + (cR + 50) ≤ cR + 200 by omega)
      omega
    · rintro σ ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr, hrw⟩
      exact ⟨fun t ht => by rw [hrw t ht, rowsY_card], hfr⟩

theorem Y_spec {lim : Limits} {P : Program} (hY : P[iY]? = some bodyY)
    (hB : P[iBot]? = some bodyBot) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0)
    (hP1 : P[iT1]? = some bodyT1) {K b p q d0 : ℕ} {S : Setup n} {C : ℕ} {xv : Fin n → ℕ}
    {top row Wc : ℕ} (hWc : Wc = W S C) (htb : tbl0 n K b ≤ top) (htop : top ≤ row)
    (hrow : row + Wc < lim.space) :
    ∀ k d : ℕ, k ≤ (ownList S C).length → d + k + 2 < lim.depth →
      YSpec lim P d K b p q d0 S C ((ownList S C).length - k) top row Wc xv
  | 0, d, _, hd => by
    intro mem yv sy Z cy env hsy hZ
    simp only [Nat.sub_zero] at cy hsy ⊢
    exact Y_base hB hLoc hH hS hP0 hP1 cy (by omega) env hsy hWc htop hrow hZ
  | k + 1, d, hk, hd => by
    have e : (ownList S C).length - (k + 1) + 1 = (ownList S C).length - k := by omega
    have ih := Y_spec (p := p) (q := q) (d0 := d0) (xv := xv) hY hB hLoc hH hS hP0 hP1 hWc htb htop hrow k (d + 1)
      (by omega) (by omega)
    rw [← e] at ih
    exact Y_step hY (by omega) (by omega) htb htop ih

end IntervalMaxCutEPTAS.Impl.F5
end


