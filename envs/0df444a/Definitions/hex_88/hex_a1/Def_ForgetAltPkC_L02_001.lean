-- Prove2me | Definitions.hex_88.hex_a1.Def_ForgetAltPkC_L02_001
-- name    : ForgetAltPkC_L02_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:25:09.285526+00:00
-- url     : https://prove2.me/theorems/88a18849-c248-5e27-80ed-01e4c7384ad6
-- title:
--   Forgetting Alternation packaged proof, part 02_001
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkC_L02_001` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_7d.hex_2a.Def_ForgetAltPkC_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA
def IncI (up : ℕ → ℕ) (Rs : ℕ → Prop) (N : ℕ) (ex ez : ℕ → ℕ) (e t : ℕ) : Prop :=
  (Anc up t (endpt Rs N (ex e)) ∧ ¬ Anc up t (endpt Rs N (ez e))) ∨
    (Anc up t (endpt Rs N (ez e)) ∧ ¬ Anc up t (endpt Rs N (ex e)))
def AsM (m K : ℕ) (μ : ℕ → ℤ) (i : ℕ) : Prop := i ≤ K ∧ arN m μ 52 i = 1
structure LoopH (c : Ctx) (N len : ℕ) (up dk : ℕ → ℕ) (Rs : ℕ → Prop) (ex ez L : ℕ → ℕ)
    (rel : ℕ → Prop) (keyLE : ℕ → ℕ → Prop) (Good : ℕ → ℕ → ℕ → Prop) (μ : ℕ → ℤ) : Prop where
  tree : TreeH up dk Rs (2 * N + 1)
  rs_lt : ∀ i, Rs i → i < 2 * N + 1
  rs_dk : ∀ i < 2 * N + 1, (Rs i ↔ dk i ≠ 0)
  hK : ((2 * N + 1 : ℕ) : ℤ) + 1 ≤ c.B
  hlen : (len : ℤ) ≤ c.B
  h5 : μ 5 = N
  hdk : ∀ i ≤ 2 * N + 1, arN c.m μ 43 i = dk i
  hup : ∀ a, Rs a → up a = upM c.m N μ a ∧ up a ≤ 2 * N + 1
  hL : ∀ p < len, arN c.m μ 51 p = L p ∧ rel (L p)
  hex : ∀ e, rel e → arN c.m μ 6 e = ex e ∧ arN c.m μ 7 e = ez e ∧ ex e < 2 * N + 1 ∧
    ez e < 2 * N + 1 ∧ (e : ℤ) ≤ c.B
  hcov : ∀ e, rel e → ∃ p < len, L p = e
  hsort : ∀ p q, p ≤ q → q < len → keyLE (L p) (L q)
  hgood : ∀ e t, rel e → Rs t → Anc up t (endpt Rs N (ex e)) → ¬ Anc up t (endpt Rs N (ez e)) →
    (∀ e', rel e' → IncI up Rs N ex ez e' t → keyLE e e') → Good t (ez e) (ex e)
  hgood' : ∀ e t, rel e → Rs t → Anc up t (endpt Rs N (ez e)) → ¬ Anc up t (endpt Rs N (ex e)) →
    (∀ e', rel e' → IncI up Rs N ex ez e' t → keyLE e e') → Good t (ex e) (ez e)
theorem Same.ar_eq {c : Ctx} {rs : List ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] rs (fun _ => False) μ μ')
    {r : ℕ} (hr : r < 64) (hrs : ∀ r' ∈ rs, r' < 64 ∧ r' ≠ r) (i : ℕ) :
    ar c.m μ' r i = ar c.m μ r i := by
  apply h
  · simp
  · intro r' hr' i' he
    have := cell_inj hr (hrs r' hr').1 he
    exact (hrs r' hr').2 this.1.symm
  · simp
theorem Same.hdr_eq {c : Ctx} {rs : List ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] rs (fun _ => False) μ μ')
    {a : ℕ} (ha : a < 200) : μ' a = μ a := by
  apply h
  · simp
  · intro r' _ i' he; have := @cell_ge c.m r' i'; omega
  · simp
theorem arN_same {c : Ctx} {rs : List ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] rs (fun _ => False) μ μ')
    {r : ℕ} (hr : r < 64) (hrs : ∀ r' ∈ rs, r' < 64 ∧ r' ≠ r) : arN c.m μ' r = arN c.m μ r := by
  funext i; simp only [arN]; rw [Same.ar_eq h hr hrs]
def vtE : Expr := addE (mulE (C 2) (hdE 5)) (C 1)
def blkS (s t : ℕ) : Stmt :=
  .seq (.ite (.eq (rdE 43 (V s)) (C 0)) (.set 9 vtE) (.set 9 (V s)))
    (.seq (.call 67 [C 0, V 9] 10) (.set t (rdE 46 (V 10))))
theorem blk_ok (c : Ctx) (P : Program) (hP : P[67]? = some findB) {N : ℕ} {up dk : ℕ → ℕ}
    {Rs : ℕ → Prop} (hT : TreeH up dk Rs (2 * N + 1)) (hrsdk : ∀ i < 2 * N + 1, (Rs i ↔ dk i ≠ 0))
    (hK : ((2 * N + 1 : ℕ) : ℤ) + 1 ≤ c.B) (s t : ℕ) (hs : s < 9) (ht : t < 9)
    {d : ℕ} (hd : d + 1 ≤ c.lim.depth) (σ : State) (hl : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B)
    (hstd : Std c σ.mem) (h5 : σ.mem 5 = N) (hdk : ∀ i ≤ 2 * N + 1, arN c.m σ.mem 43 i = dk i)
    (y : ℕ) (hy : y < 2 * N + 1) (hsy : σ.loc s = y) (As : ℕ → Prop) (Rt : ℕ → ℕ)
    (hU : UFI (2 * N + 1) (arN c.m σ.mem 44) (arN c.m σ.mem 45) Rt)
    (hTI : TopI (2 * N + 1) up As (arN c.m σ.mem 46) Rt) (Q : State → Prop)
    (hQ : ∀ l' : ℕ → ℤ, (∀ x, 0 ≤ l' x ∧ l' x ≤ c.B) →
      l' t = (nua up As (endpt Rs N y) : ℤ) → (∀ x, x ≠ 9 → x ≠ 10 → x ≠ t → l' x = σ.loc x) →
      Q ⟨l', σ.mem⟩) :
    Ends c.lim P d (blkS s t) σ (TF (2 * N + 1) + 40) Q := by
  have hPB : PB c.B σ := ⟨hl, hstd.1⟩
  have h4 := hstd.2
  have hB0 := c.B_nonneg
  set K := 2 * N + 1 with hKdef
  have hyK : endpt Rs N y ≤ K := by unfold endpt; split_ifs <;> omega
  refine Ends.seqR (fun σ' => σ'.mem = σ.mem ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧
      σ'.loc 9 = endpt Rs N y ∧ ∀ x, x ≠ 9 → σ'.loc x = σ.loc x) (T₁ := 25) (T₂ := TF K + 15)
    (Ends.ite' 13 (sfc hPB _ rfl) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost, rdE, A, V, C, hdE, addE, mulE])) ?_ (by omega)
  · simp only [Cond.Holds, rd_val h4 43 (V s) y (by simp [hsy]), val_C] at hc
    have hz : dk y = 0 := by rw [← hdk y (by omega)]; have := arN_eq hstd 43 y; omega
    have hnr : ¬ Rs y := fun h => ((hrsdk y hy).1 h) hz
    refine Ends.set' (sfe hPB _ rfl) (by decide) ⟨rfl, ?_, ?_, fun x hx => by simp [hx]⟩
    · refine locs_update hl 9 ?_ ?_ <;> simp only [vtE, val_add, val_mul, val_C, val_hdE, h5] <;>
        push_cast <;> omega
    · simp only [Function.update_self, vtE, val_add, val_mul, val_C, val_hdE, h5, endpt, if_neg hnr]
      push_cast; ring
  · simp only [Cond.Holds, rd_val h4 43 (V s) y (by simp [hsy]), val_C] at hc
    have hz : dk y ≠ 0 := by
      rw [← hdk y (by omega)]; have := arN_eq hstd 43 y; intro h0; apply hc; omega
    have hr : Rs y := (hrsdk y hy).2 hz
    refine Ends.set' trivial (by simp [Expr.cost, V]) ⟨rfl, ?_, ?_, fun x hx => by simp [hx]⟩
    · exact locs_update hl 9 (hl s).1 (hl s).2
    · simp [hsy, endpt, hr]
  rintro σ1 ⟨hm1, hl1, h19, h1o⟩
  have hPB1 : PB c.B ⟨σ1.loc, σ1.mem⟩ := ⟨hl1, hm1 ▸ hstd.1⟩
  refine Ends.seqR (fun σ' => σ'.mem = σ.mem ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧
      σ'.loc 10 = Rt (endpt Rs N y) ∧ ∀ x, x ≠ 9 → x ≠ 10 → σ'.loc x = σ.loc x)
    (T₁ := TF K + 4) (T₂ := 11)
    (call1 (find_spec c P K (by omega) Rt (endpt Rs N y) hyK) hP (by omega) (by omega) hPB1 rfl
      (by simp [h19]) (by positivity) (by omega) (hm1 ▸ hstd) (hm1 ▸ hU) ?_
      (by simp only [TF, V, Expr.cost]; omega)) ?_ (by omega)
  · rintro μ' r - h0 h1 ⟨h3, rfl⟩
    refine ⟨h3.trans hm1, locs_update hl1 10 h0 h1, by simp, fun x hx9 hx10 => ?_⟩
    simp only [Function.update_of_ne hx10]; exact h1o x hx9
  rintro σ2 ⟨hm2, hl2, h210, h2o⟩
  have hPB2 : PB c.B σ2 := ⟨hl2, hm2 ▸ hstd.1⟩
  have hrd := rd_val (σ := σ2) (hm2 ▸ h4) 46 (V 10) (Rt (endpt Rs N y)) (by simp [h210])
  refine Ends.set' (sfe hPB2 _ rfl) (by decide) ?_
  rw [hrd, hm2]
  refine hQ _ (locs_update hl2 t (ar_nonneg hstd _ _) (ar_le hstd _ _)) ?_ ?_
  · simp only [Function.update_self]; rw [← arN_eq hstd, hTI.1 _ hyK]
  · intro x hx9 hx10 hxt
    rw [Function.update_of_ne hxt]; exact h2o x hx9 hx10
def ChRs : List ℕ := [41, 42, 44, 45, 46, 52]
structure LInvAt (c : Ctx) (N len : ℕ) (up : ℕ → ℕ) (Rs : ℕ → Prop) (ex ez L : ℕ → ℕ)
    (Good : ℕ → ℕ → ℕ → Prop) (μ1 : ℕ → ℤ) (σ : State) (j a b go : ℕ) : Prop where
  std : Std c σ.mem
  same : Same c [] ChRs (fun _ => False) μ1 σ.mem
  loc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B
  l1 : σ.loc 1 = len
  l2 : σ.loc 2 = j
  l3 : σ.loc 3 = a
  l4 : σ.loc 4 = b
  l7 : σ.loc 7 = go
  jle : j ≤ len
  gole : go ≤ 1
  go0 : go = 0 → j = len ∧ a = b
  j0 : j = 0 → a = b
  uf : ∃ Rt, UFI (2 * N + 1) (arN c.m σ.mem 44) (arN c.m σ.mem 45) Rt ∧
    TopI (2 * N + 1) up (AsM c.m (2 * N + 1) σ.mem) (arN c.m σ.mem 46) Rt
  asg : ∀ i ≤ 2 * N + 1, arN c.m σ.mem 52 i ≤ 1
  asok : AsOK Rs (AsM c.m (2 * N + 1) σ.mem)
  good : ∀ t, AsM c.m (2 * N + 1) σ.mem t → Good t (arN c.m σ.mem 41 t) (arN c.m σ.mem 42 t)
  oriB : ∀ i < 2 * N + 1, arN c.m σ.mem 41 i ≤ 2 * N ∧ arN c.m σ.mem 42 i ≤ 2 * N
  cur : 1 ≤ j → σ.loc 5 = ex (L (j - 1)) ∧ σ.loc 6 = ez (L (j - 1)) ∧
    a = nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex (L (j - 1)))) ∧
    b = nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez (L (j - 1))))
  cov : ∀ p, p + 1 < j → ∀ t, Rs t → IncI up Rs N ex ez (L p) t → AsM c.m (2 * N + 1) σ.mem t
noncomputable def LVf (c : Ctx) (N len : ℕ) (σ : State) : ℕ :=
  (len - (σ.loc 2).toNat) +
    ((Finset.range (2 * N + 2)).filter (fun i => arN c.m σ.mem 52 i ≠ 1)).card + (σ.loc 7).toNat
def loadS : Stmt :=
  .seq (.set 8 (rdE 51 (V 2))) (.seq (.set 5 (rdE 6 (V 8))) (.seq (.set 6 (rdE 7 (V 8)))
    (.seq (blkS 5 3) (.seq (blkS 6 4) (.set 2 (addE (V 2) (C 1)))))))
theorem chrs_ne (r : ℕ) (hr : r < 64) (h : r ∉ ChRs) : ∀ r' ∈ ChRs, r' < 64 ∧ r' ≠ r := by
  intro r' hr'
  simp only [ChRs, List.mem_cons, List.not_mem_nil, or_false] at hr' h
  refine ⟨by omega, ?_⟩
  rintro rfl; tauto
theorem load_ok (c : Ctx) (P : Program) (hP : P[67]? = some findB) {N len : ℕ} {up dk : ℕ → ℕ}
    {Rs : ℕ → Prop} {ex ez L : ℕ → ℕ} {rel : ℕ → Prop} {keyLE : ℕ → ℕ → Prop}
    {Good : ℕ → ℕ → ℕ → Prop} {μ1 : ℕ → ℤ}
    (hH : LoopH c N len up dk Rs ex ez L rel keyLE Good μ1) {d : ℕ} (hd : d + 1 ≤ c.lim.depth)
    (σ : State) (j a : ℕ) (H : LInvAt c N len up Rs ex ez L Good μ1 σ j a a 1) (hj : j < len) :
    Ends c.lim P d loadS σ (2 * TF (2 * N + 1) + 120)
      (fun σ' => (∃ j a b go, LInvAt c N len up Rs ex ez L Good μ1 σ' j a b go) ∧
        LVf c N len σ' < LVf c N len σ) := by
  have hB0 := c.B_nonneg
  have hstd := H.std
  have hl := H.loc
  have hPB : PB c.B σ := ⟨hl, hstd.1⟩
  have h4 := hstd.2
  have hm51 := arN_same H.same (r := 51) (by norm_num) (chrs_ne 51 (by norm_num) (by decide))
  have hm6 := arN_same H.same (r := 6) (by norm_num) (chrs_ne 6 (by norm_num) (by decide))
  have hm7 := arN_same H.same (r := 7) (by norm_num) (chrs_ne 7 (by norm_num) (by decide))
  have hm43 := arN_same H.same (r := 43) (by norm_num) (chrs_ne 43 (by norm_num) (by decide))
  have h5 : σ.mem 5 = N := (Same.hdr_eq H.same (by norm_num)).trans hH.h5
  have hdk : ∀ i ≤ 2 * N + 1, arN c.m σ.mem 43 i = dk i := by
    intro i hi; rw [hm43]; exact hH.hdk i hi
  obtain ⟨hLj, hrel⟩ := hH.hL j hj
  obtain ⟨hxe, hze, hxlt, hzlt, heB⟩ := hH.hex (L j) hrel
  obtain ⟨Rt, hU, hTI⟩ := H.uf
  have hlenB := hH.hlen
  refine Ends.seq' 10 (2 * TF (2 * N + 1) + 110) ?_ (by omega)
  refine Ends.set' (sfe hPB _ rfl) (by decide) ?_
  rw [rd_val h4 51 (V 2) j (by simp [H.l2]), ← arN_eq hstd, hm51, hLj]
  set σ1 : State := { σ with loc := Function.update σ.loc 8 (L j : ℤ) } with hσ1
  have hl1 : ∀ x, 0 ≤ σ1.loc x ∧ σ1.loc x ≤ c.B := locs_update hl 8 (by positivity) heB
  have hPB1 : PB c.B σ1 := ⟨hl1, hstd.1⟩
  refine Ends.seq' 10 (2 * TF (2 * N + 1) + 100) ?_ (by omega)
  refine Ends.set' (sfe hPB1 _ rfl) (by decide) ?_
  rw [rd_val (σ := σ1) h4 6 (V 8) (L j) (by simp [σ1]), ← arN_eq hstd, hm6, hxe]
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 5 (ex (L j) : ℤ) } with hσ2
  have hl2 : ∀ x, 0 ≤ σ2.loc x ∧ σ2.loc x ≤ c.B :=
    locs_update hl1 5 (by positivity) (by have := hH.hK; push_cast at this ⊢; omega)
  have hPB2 : PB c.B σ2 := ⟨hl2, hstd.1⟩
  refine Ends.seq' 10 (2 * TF (2 * N + 1) + 90) ?_ (by omega)
  refine Ends.set' (sfe hPB2 _ rfl) (by decide) ?_
  rw [rd_val (σ := σ2) h4 7 (V 8) (L j) (by simp [σ2, σ1]), ← arN_eq hstd, hm7, hze]
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 6 (ez (L j) : ℤ) } with hσ3
  have hl3 : ∀ x, 0 ≤ σ3.loc x ∧ σ3.loc x ≤ c.B :=
    locs_update hl2 6 (by positivity) (by have := hH.hK; push_cast at this ⊢; omega)
  have hσ3l : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 8 → σ3.loc x = σ.loc x := by
    intro x h5' h6' h8'
    simp [σ3, σ2, σ1, Function.update_of_ne h5', Function.update_of_ne h6', Function.update_of_ne h8']
  refine Ends.seq' (TF (2 * N + 1) + 40) (TF (2 * N + 1) + 50) ?_ (by omega)
  refine blk_ok c P hP hH.tree hH.rs_dk hH.hK 5 3 (by norm_num) (by norm_num) hd σ3 hl3 hstd h5 hdk
    (ex (L j)) hxlt (by simp [σ3, σ2]) _ Rt hU hTI _ ?_
  intro l4 hl4 hl43 hl4o
  refine Ends.seq' (TF (2 * N + 1) + 40) 10 ?_ (by omega)
  refine blk_ok c P hP hH.tree hH.rs_dk hH.hK 6 4 (by norm_num) (by norm_num) hd ⟨l4, σ.mem⟩ hl4
    hstd h5 hdk (ez (L j)) hzlt (by dsimp only; rw [hl4o 6 (by norm_num) (by norm_num) (by norm_num)]; simp [σ3])
    _ Rt hU hTI _ ?_
  intro l5 hl5 hl54 hl5o
  dsimp only at hl5o
  have hPB5 : PB c.B ⟨l5, σ.mem⟩ := ⟨hl5, hstd.1⟩
  have h52 : l5 2 = j := by
    rw [hl5o 2 (by norm_num) (by norm_num) (by norm_num), hl4o 2 (by norm_num) (by norm_num)
      (by norm_num), hσ3l 2 (by norm_num) (by norm_num) (by norm_num), H.l2]
  refine Ends.set' (sfe hPB5 _ rfl) (by decide) ?_
  simp only [val_add, val_V, val_C, h52]
  have ho : ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 8 → x ≠ 9 → x ≠ 10 →
      l5 x = σ.loc x := by
    intro x h3 h4' h5' h6 h8 h9 h10
    rw [hl5o x h9 h10 h4', hl4o x h9 h10 h3, hσ3l x h5' h6 h8]
  have hj1 : j + 1 - 1 = j := by omega
  refine ⟨⟨j + 1, nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex (L j))),
    nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez (L j))), 1, ?_⟩, ?_⟩
  · exact {
      std := hstd
      same := H.same
      loc := locs_update hl5 2 (by positivity) (by push_cast; omega)
      l1 := by
        dsimp only
        rw [Function.update_of_ne (by norm_num), ho 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num), H.l1]
      l2 := by simp
      l3 := by
        dsimp only
        rw [Function.update_of_ne (by norm_num), hl5o 3 (by norm_num) (by norm_num) (by norm_num),
          hl43]
      l4 := by dsimp only; rw [Function.update_of_ne (by norm_num), hl54]
      l7 := by
        dsimp only
        rw [Function.update_of_ne (by norm_num), ho 7 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num), H.l7]
      jle := by omega
      gole := le_rfl
      go0 := fun h => absurd h (by norm_num)
      j0 := fun h => absurd h (by omega)
      uf := ⟨Rt, hU, hTI⟩
      asg := H.asg
      asok := H.asok
      good := H.good
      oriB := H.oriB
      cur := by
        intro _
        rw [hj1]
        refine ⟨?_, ?_, rfl, rfl⟩
        · dsimp only
          rw [Function.update_of_ne (by norm_num), hl5o 5 (by norm_num) (by norm_num) (by norm_num),
            hl4o 5 (by norm_num) (by norm_num) (by norm_num)]; simp [σ3, σ2]
        · dsimp only
          rw [Function.update_of_ne (by norm_num), hl5o 6 (by norm_num) (by norm_num) (by norm_num),
            hl4o 6 (by norm_num) (by norm_num) (by norm_num)]; simp [σ3]
      cov := by
        intro p hp t ht hinc
        by_cases hpj : p + 1 < j
        · exact H.cov p hpj t ht hinc
        · have hpj' : p = j - 1 := by omega
          have hj1' : 1 ≤ j := by omega
          obtain ⟨-, -, ha, hb⟩ := H.cur hj1'
          subst hpj'
          have heq : nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex (L (j - 1)))) =
              nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez (L (j - 1)))) := ha.symm.trans hb
          rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hH.tree.done H.asok endpt_dom endpt_dom heq h1 h2
          · exact hH.tree.done H.asok endpt_dom endpt_dom heq.symm h1 h2 }
  · have e7 : Function.update l5 2 ((j : ℤ) + ((1 : ℕ) : ℤ)) 7 = 1 := by
      rw [Function.update_of_ne (by norm_num), ho 7 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), H.l7]; rfl
    simp only [LVf, Function.update_self, H.l2, H.l7, e7]
    omega
def assignS (vt vo vi x : ℕ) : Stmt :=
  .seq (wr 41 (V vt) (V vo)) (.seq (wr 42 (V vt) (V vi)) (.seq (wr 52 (V vt) (C 1))
    (.call 68 [C 0, V vt] x)))
theorem card_filter_upd_lt (K : ℕ) (f : ℕ → ℕ) {t : ℕ} (ht : t ≤ K) (hf : f t ≠ 1) :
    ((Finset.range (K + 1)).filter (fun i => Function.update f t 1 i ≠ 1)).card <
      ((Finset.range (K + 1)).filter (fun i => f i ≠ 1)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨t, by simp [Finset.mem_range]; omega, by simp⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_cases hit : i = t
    · subst hit; simp at hi
    · rw [Function.update_of_ne hit] at hi; exact hi.2
theorem assign_core (c : Ctx) (P : Program) (hP67 : P[67]? = some findB)
    (hP68 : P[68]? = some unionB) {N len : ℕ} {up dk : ℕ → ℕ}
    {Rs : ℕ → Prop} {ex ez L : ℕ → ℕ} {rel : ℕ → Prop} {keyLE : ℕ → ℕ → Prop}
    {Good : ℕ → ℕ → ℕ → Prop} {μ1 : ℕ → ℤ}
    (hH : LoopH c N len up dk Rs ex ez L rel keyLE Good μ1) {d : ℕ} (hd : d + 2 ≤ c.lim.depth)
    (σ : State) (hstd : Std c σ.mem) (hl : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B)
    (hsame : Same c [] ChRs (fun _ => False) μ1 σ.mem) (vt vo vi x : ℕ) (t o i : ℕ)
    (hvt : σ.loc vt = t) (hvo : σ.loc vo = o) (hvi : σ.loc vi = i) (ho : o < 2 * N + 1)
    (hi : i < 2 * N + 1) (Rt : ℕ → ℕ)
    (hU : UFI (2 * N + 1) (arN c.m σ.mem 44) (arN c.m σ.mem 45) Rt)
    (hTI : TopI (2 * N + 1) up (AsM c.m (2 * N + 1) σ.mem) (arN c.m σ.mem 46) Rt)
    (hA : AsOK Rs (AsM c.m (2 * N + 1) σ.mem)) (ht : Rs t) (htA : ¬ AsM c.m (2 * N + 1) σ.mem t)
    (Q : State → Prop)
    (hQ : ∀ μ'' : ℕ → ℤ, Std c μ'' → Same c [] ChRs (fun _ => False) μ1 μ'' →
      (∃ Rt', UFI (2 * N + 1) (arN c.m μ'' 44) (arN c.m μ'' 45) Rt' ∧
        TopI (2 * N + 1) up (AsM c.m (2 * N + 1) μ'') (arN c.m μ'' 46) Rt') →
      AsM c.m (2 * N + 1) μ'' = (fun j => AsM c.m (2 * N + 1) σ.mem j ∨ j = t) →
      arN c.m μ'' 41 = Function.update (arN c.m σ.mem 41) t o →
      arN c.m μ'' 42 = Function.update (arN c.m σ.mem 42) t i →
      arN c.m μ'' 52 = Function.update (arN c.m σ.mem 52) t 1 →
      Q ⟨Function.update σ.loc x (nua up (AsM c.m (2 * N + 1) σ.mem) (up t) : ℤ), μ''⟩) :
    Ends c.lim P d (assignS vt vo vi x) σ (2 * TF (2 * N + 1) + 240) Q := by
  have hB0 := c.B_nonneg
  have hK := hH.hK
  have htK : t ≤ 2 * N + 1 := by have := hH.rs_lt t ht; omega
  have hPB : PB c.B σ := ⟨hl, hstd.1⟩
  have h4 := hstd.2
  have h5 : σ.mem 5 = N := (Same.hdr_eq hsame (by norm_num)).trans hH.h5
  have hm36 := arN_same hsame (r := 36) (by norm_num) (chrs_ne 36 (by norm_num) (by decide))
  obtain ⟨hupt, hupK⟩ := hH.hup t ht
  unfold assignS
  refine Ends.seq' 10 (2 * TF (2 * N + 1) + 230) ?_ (by omega)
  refine Ends.wr (r := 41) (i := t) hPB h4 (by norm_num) rfl rfl (by simp [hvt]) (by push_cast; omega)
    (by simp [Expr.cost, A, V, C, hdE, addE, mulE]) ?_
  rw [val_V, hvo]
  set μa := Function.update σ.mem (cell c.m 41 t) (o : ℤ) with hμa
  have hsa : Std c μa := Std.store_arr hstd (by positivity) (by push_cast; omega)
  have hPBa : PB c.B ⟨σ.loc, μa⟩ := ⟨hl, hsa.1⟩
  refine Ends.seq' 10 (2 * TF (2 * N + 1) + 220) ?_ (by omega)
  refine Ends.wr (r := 42) (i := t) (σ := ⟨σ.loc, μa⟩) hPBa hsa.2 (by norm_num) rfl rfl
    (by simp [hvt]) (by push_cast; omega) (by simp [Expr.cost, A, V, C, hdE, addE, mulE]) ?_
  simp only [val_V, hvi]
  set μb := Function.update μa (cell c.m 42 t) (i : ℤ) with hμb
  have hsb : Std c μb := Std.store_arr hsa (by positivity) (by push_cast; omega)
  have hPBb : PB c.B ⟨σ.loc, μb⟩ := ⟨hl, hsb.1⟩
  refine Ends.seq' 10 (2 * TF (2 * N + 1) + 210) ?_ (by omega)
  refine Ends.wr (r := 52) (i := t) (σ := ⟨σ.loc, μb⟩) hPBb hsb.2 (by norm_num) rfl rfl
    (by simp [hvt]) (by push_cast; omega) (by simp [Expr.cost, A, V, C, hdE, addE, mulE]) ?_
  simp only [val_C, Nat.cast_one]
  set μc := Function.update μb (cell c.m 52 t) (1 : ℤ) with hμc
  have hsc : Std c μc := Std.store_arr hsb (by norm_num) (by omega)
  have hPBc : PB c.B ⟨σ.loc, μc⟩ := ⟨hl, hsc.1⟩
  have e44 : arN c.m μc 44 = arN c.m σ.mem 44 := by
    rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have e45 : arN c.m μc 45 = arN c.m σ.mem 45 := by
    rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have e46 : arN c.m μc 46 = arN c.m σ.mem 46 := by
    rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have e36 : arN c.m μc 36 = arN c.m σ.mem 36 := by
    rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have e41 : arN c.m μc 41 = Function.update (arN c.m σ.mem 41) t o := by
    rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
      arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa, arN_upd_same]; simp
  have e42 : arN c.m μc 42 = Function.update (arN c.m σ.mem 42) t i := by
    rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb, arN_upd_same,
      hμa, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; simp
  have e52 : arN c.m μc 52 = Function.update (arN c.m σ.mem 52) t 1 := by
    rw [hμc, arN_upd_same, hμb, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
      hμa, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; simp
  have h5c : μc 5 = N := by
    rw [hμc, Function.update_of_ne (by have := @cell_ge c.m 52 t; omega), hμb,
      Function.update_of_ne (by have := @cell_ge c.m 42 t; omega), hμa,
      Function.update_of_ne (by have := @cell_ge c.m 41 t; omega), h5]
  have hsame_c : Same c [] ChRs (fun _ => False) μ1 μc := by
    refine hsame.trans ?_
    rw [hμc, hμb, hμa]
    exact ((Same.store_arr (r := 41) (i := t) (by simp [ChRs]) σ.mem (o : ℤ)).trans
      (Same.store_arr (r := 42) (i := t) (by simp [ChRs]) _ (i : ℤ))).trans
      (Same.store_arr (r := 52) (i := t) (by simp [ChRs]) _ 1)
  have hAs : AsM c.m (2 * N + 1) μc = (fun j => AsM c.m (2 * N + 1) σ.mem j ∨ j = t) := by
    funext j; apply propext
    simp only [AsM, e52]
    by_cases hj : j = t
    · subst hj; simp [htK]
    · rw [Function.update_of_ne hj]; simp [hj]
  refine call1 (union_spec c P hP67 N hK hH.tree (AsM c.m (2 * N + 1) σ.mem) Rt t) hP68
    (by omega) (by omega) hPBc rfl (by simp [hvt]) (by positivity) (by push_cast; omega) hsc
    ⟨h5c, by rw [e44, e45]; exact hU, by rw [e46]; exact hTI, hA, ht, htA, htK,
      by rw [hupt]; unfold upM; rw [e36, hm36], hupK⟩ ?_ (by simp only [Expr.cost, V]; omega)
  rintro μ'' r hs'' - - ⟨⟨Rt', hU', hTI'⟩, hr, hsame''⟩
  have f52 := arN_same hsame'' (r := 52) (by norm_num) (by decide)
  have f41 := arN_same hsame'' (r := 41) (by norm_num) (by decide)
  have f42 := arN_same hsame'' (r := 42) (by norm_num) (by decide)
  have hAs'' : AsM c.m (2 * N + 1) μ'' = (fun j => AsM c.m (2 * N + 1) σ.mem j ∨ j = t) := by
    rw [← hAs]; funext j; simp only [AsM, f52]
  rw [hr]
  refine hQ μ'' hs'' (hsame_c.trans (hsame''.mono (by simp) (by simp [ChRs]) (fun _ h => h)))
    ⟨Rt', hU', by rw [hAs'']; exact hTI'⟩ hAs'' (by rw [f41, e41]) (by rw [f42, e42])
    (by rw [f52, e52])
theorem assign_post {c : Ctx} {N len : ℕ} {up dk : ℕ → ℕ}
    {Rs : ℕ → Prop} {ex ez L : ℕ → ℕ} {rel : ℕ → Prop} {keyLE : ℕ → ℕ → Prop}
    {Good : ℕ → ℕ → ℕ → Prop} {μ1 : ℕ → ℤ}
    (hH : LoopH c N len up dk Rs ex ez L rel keyLE Good μ1) {σ : State} {j a b : ℕ}
    (H : LInvAt c N len up Rs ex ez L Good μ1 σ j a b 1) (x : ℕ) (hx : x = 3 ∨ x = 4) (t o i : ℕ)
    (ht : Rs t) (htA : ¬ AsM c.m (2 * N + 1) σ.mem t) (hgt : Good t o i) (ho : o < 2 * N + 1)
    (hi : i < 2 * N + 1)
    (a' b' : ℕ) (ha' : x = 3 → a' = nua up (AsM c.m (2 * N + 1) σ.mem) (up t) ∧ b' = b)
    (hb' : x = 4 → b' = nua up (AsM c.m (2 * N + 1) σ.mem) (up t) ∧ a' = a)
    (hcur : 1 ≤ j → a' = nua up (fun k => AsM c.m (2 * N + 1) σ.mem k ∨ k = t)
        (endpt Rs N (ex (L (j - 1)))) ∧
      b' = nua up (fun k => AsM c.m (2 * N + 1) σ.mem k ∨ k = t) (endpt Rs N (ez (L (j - 1)))))
    (hj1 : 1 ≤ j) (hab' : j = 0 → a' = b')
    (μ'' : ℕ → ℤ) (hs'' : Std c μ'') (hsame'' : Same c [] ChRs (fun _ => False) μ1 μ'')
    (huf : ∃ Rt', UFI (2 * N + 1) (arN c.m μ'' 44) (arN c.m μ'' 45) Rt' ∧
        TopI (2 * N + 1) up (AsM c.m (2 * N + 1) μ'') (arN c.m μ'' 46) Rt')
    (hAs : AsM c.m (2 * N + 1) μ'' = (fun j => AsM c.m (2 * N + 1) σ.mem j ∨ j = t))
    (e41 : arN c.m μ'' 41 = Function.update (arN c.m σ.mem 41) t o)
    (e42 : arN c.m μ'' 42 = Function.update (arN c.m σ.mem 42) t i)
    (e52 : arN c.m μ'' 52 = Function.update (arN c.m σ.mem 52) t 1) :
    LInvAt c N len up Rs ex ez L Good μ1
      ⟨Function.update σ.loc x (nua up (AsM c.m (2 * N + 1) σ.mem) (up t) : ℤ), μ''⟩ j a' b' 1 ∧
    LVf c N len ⟨Function.update σ.loc x (nua up (AsM c.m (2 * N + 1) σ.mem) (up t) : ℤ), μ''⟩ <
      LVf c N len σ := by
  have hB0 := c.B_nonneg
  have hK := hH.hK
  have htK : t ≤ 2 * N + 1 := by have := hH.rs_lt t ht; omega
  have hupK := (hH.hup t ht).2
  have hnb : (nua up (AsM c.m (2 * N + 1) σ.mem) (up t) : ℤ) ≤ c.B := by
    have : nua up (AsM c.m (2 * N + 1) σ.mem) (up t) ≤ 2 * N + 1 := by
      obtain ⟨-, -, -, -, hd⟩ := hH.tree.nua_props H.asok (hH.tree.dom_up (Or.inl ht))
      rcases hd with hd | hd
      · have := hH.rs_lt _ hd; omega
      · omega
    push_cast at hK ⊢; omega
  have hl' := locs_update H.loc x (v := (nua up (AsM c.m (2 * N + 1) σ.mem) (up t) : ℤ))
    (by positivity) hnb
  have hx2 : x ≠ 2 := by omega
  have hx7 : x ≠ 7 := by omega
  have hx1 : x ≠ 1 := by omega
  have hx5 : x ≠ 5 := by omega
  have hx6 : x ≠ 6 := by omega
  refine ⟨{
      std := hs''
      same := hsame''
      loc := hl'
      l1 := by dsimp only; rw [Function.update_of_ne hx1.symm, H.l1]
      l2 := by dsimp only; rw [Function.update_of_ne hx2.symm, H.l2]
      l3 := by
        dsimp only
        rcases hx with rfl | rfl
        · rw [Function.update_self, (ha' rfl).1]
        · rw [Function.update_of_ne (by norm_num), H.l3, (hb' rfl).2]
      l4 := by
        dsimp only
        rcases hx with rfl | rfl
        · rw [Function.update_of_ne (by norm_num), H.l4, (ha' rfl).2]
        · rw [Function.update_self, (hb' rfl).1]
      l7 := by dsimp only; rw [Function.update_of_ne hx7.symm, H.l7]
      jle := H.jle
      gole := le_rfl
      go0 := fun h => absurd h (by norm_num)
      j0 := hab'
      uf := huf
      asg := by
        intro k hk; rw [e52]
        by_cases hkt : k = t
        · subst hkt; simp
        · rw [Function.update_of_ne hkt]; exact H.asg k hk
      asok := by
        rw [hAs]; rintro k (hk | rfl)
        · exact H.asok k hk
        · exact ht
      good := by
        intro k hk
        rw [hAs] at hk
        rw [e41, e42]
        by_cases hkt : k = t
        · subst hkt; simp only [Function.update_self]; exact hgt
        · rw [Function.update_of_ne hkt, Function.update_of_ne hkt]
          exact H.good k (hk.resolve_right hkt)
      oriB := by
        intro k hk
        rw [e41, e42]
        by_cases hkt : k = t
        · subst hkt; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne hkt, Function.update_of_ne hkt]; exact H.oriB k hk
      cur := by
        intro hj
        obtain ⟨h5, h6, -, -⟩ := H.cur hj
        rw [hAs]
        exact ⟨by dsimp only; rw [Function.update_of_ne hx5.symm, h5],
          by dsimp only; rw [Function.update_of_ne hx6.symm, h6], hcur hj⟩
      cov := by
        intro p hp k hk hinc
        rw [hAs]; exact Or.inl (H.cov p hp k hk hinc) }, ?_⟩
  simp only [LVf]
  rw [Function.update_of_ne hx2.symm, Function.update_of_ne hx7.symm, e52]
  have hlt := card_filter_upd_lt (2 * N + 1) (arN c.m σ.mem 52) htK (by
    intro h1; exact htA ⟨htK, h1⟩)
  have e : 2 * N + 1 + 1 = 2 * N + 2 := by ring
  rw [e] at hlt
  omega
def bodyL : Stmt :=
  .ite (.eq (V 3) (V 4)) (.ite (.lt (V 2) (V 1)) loadS (.set 7 (C 0)))
    (.ite (.lt (rdE 43 (V 4)) (addE (rdE 43 (V 3)) (C 1))) (assignS 3 6 5 3) (assignS 4 5 6 4))
theorem body_ok (c : Ctx) (P : Program) (hP67 : P[67]? = some findB)
    (hP68 : P[68]? = some unionB) {N len : ℕ} {up dk : ℕ → ℕ}
    {Rs : ℕ → Prop} {ex ez L : ℕ → ℕ} {rel : ℕ → Prop} {keyLE : ℕ → ℕ → Prop}
    {Good : ℕ → ℕ → ℕ → Prop} {μ1 : ℕ → ℤ}
    (hH : LoopH c N len up dk Rs ex ez L rel keyLE Good μ1) {d : ℕ} (hd : d + 2 ≤ c.lim.depth)
    (σ : State) (j a b : ℕ) (H : LInvAt c N len up Rs ex ez L Good μ1 σ j a b 1) :
    Ends c.lim P d bodyL σ (2 * TF (2 * N + 1) + 300)
      (fun σ' => (∃ j a b go, LInvAt c N len up Rs ex ez L Good μ1 σ' j a b go) ∧
        LVf c N len σ' < LVf c N len σ) := by
  have hB0 := c.B_nonneg
  have hstd := H.std
  have hl := H.loc
  have hPB : PB c.B σ := ⟨hl, hstd.1⟩
  have h4 := hstd.2
  refine Ends.ite' (2 * TF (2 * N + 1) + 270) (sfc hPB _ rfl) (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost, V]; omega)
  · simp only [Cond.Holds, val_V, H.l3, H.l4, Nat.cast_inj] at hc
    subst hc
    refine Ends.ite' (2 * TF (2 * N + 1) + 120) (sfc hPB _ rfl) (fun hc' => ?_) (fun hc' => ?_)
      (by simp [Cond.cost, Expr.cost, V]; omega)
    · simp only [Cond.Holds, val_V, H.l2, H.l1, Nat.cast_lt] at hc'
      exact load_ok c P hP67 hH (by omega) σ j a H hc'
    · simp only [Cond.Holds, val_V, H.l2, H.l1, Nat.cast_lt, not_lt] at hc'
      have hjl : j = len := le_antisymm H.jle hc'
      refine Ends.set' (sfe hPB _ rfl) (by simp [Expr.cost, C]) ⟨⟨j, a, a, 0, ?_⟩, ?_⟩
      · exact {
          std := hstd
          same := H.same
          loc := locs_update hl 7 le_rfl hB0
          l1 := by dsimp only; rw [Function.update_of_ne (by norm_num), H.l1]
          l2 := by dsimp only; rw [Function.update_of_ne (by norm_num), H.l2]
          l3 := by dsimp only; rw [Function.update_of_ne (by norm_num), H.l3]
          l4 := by dsimp only; rw [Function.update_of_ne (by norm_num), H.l4]
          l7 := by simp
          jle := H.jle
          gole := by norm_num
          go0 := fun _ => ⟨hjl, rfl⟩
          j0 := fun _ => rfl
          uf := H.uf
          asg := H.asg
          asok := H.asok
          good := H.good
          oriB := H.oriB
          cur := by
            intro hj
            obtain ⟨h5, h6, h7, h8⟩ := H.cur hj
            exact ⟨by dsimp only; rw [Function.update_of_ne (by norm_num), h5],
              by dsimp only; rw [Function.update_of_ne (by norm_num), h6], h7, h8⟩
          cov := H.cov }
      · simp only [LVf, Function.update_self, H.l7, H.l2]
        rw [Function.update_of_ne (by norm_num), H.l2]
        simp
  · 
    simp only [Cond.Holds, val_V, H.l3, H.l4, Nat.cast_inj] at hc
    have hj1 : 1 ≤ j := by
      by_contra h0; exact hc (H.j0 (by omega))
    obtain ⟨h5l, h6l, ha, hb⟩ := H.cur hj1
    set e := L (j - 1) with he
    obtain ⟨-, hrel⟩ := hH.hL (j - 1) (by have := H.jle; omega)
    obtain ⟨-, -, hxlt, hzlt, -⟩ := hH.hex e hrel
    have hm43 := arN_same H.same (r := 43) (by norm_num) (chrs_ne 43 (by norm_num) (by decide))
    obtain ⟨Rt, hU, hTI⟩ := H.uf
    have haK : a ≤ 2 * N + 1 := by
      rw [ha]; obtain ⟨-, -, -, -, hd⟩ := hH.tree.nua_props H.asok (endpt_dom (Rs := Rs) (N := N)
        (y := ex e))
      rcases hd with hd | hd
      · have := hH.rs_lt _ hd; omega
      · omega
    have hbK : b ≤ 2 * N + 1 := by
      rw [hb]; obtain ⟨-, -, -, -, hd⟩ := hH.tree.nua_props H.asok (endpt_dom (Rs := Rs) (N := N)
        (y := ez e))
      rcases hd with hd | hd
      · have := hH.rs_lt _ hd; omega
      · omega
    have hda : (rdE 43 (V 3)).val σ = dk a := by
      rw [rd_val h4 43 (V 3) a (by simp [H.l3]), ← arN_eq hstd, hm43, hH.hdk a haK]
    have hdb : (rdE 43 (V 4)).val σ = dk b := by
      rw [rd_val h4 43 (V 4) b (by simp [H.l4]), ← arN_eq hstd, hm43, hH.hdk b hbK]
    have hmin : ∀ t, Rs t → ¬ AsM c.m (2 * N + 1) σ.mem t → ∀ e', rel e' →
        IncI up Rs N ex ez e' t → keyLE e e' := by
      intro t ht htA e' hrel' hinc
      obtain ⟨q, hq, rfl⟩ := hH.hcov e' hrel'
      by_cases hqj : q + 1 < j
      · exact absurd (H.cov q hqj t ht hinc) htA
      · exact hH.hsort (j - 1) q (by omega) hq
    refine Ends.ite' (2 * TF (2 * N + 1) + 240) (sfc hPB _ rfl) (fun hc' => ?_) (fun hc' => ?_)
      (by simp [Cond.cost, Expr.cost, V, rdE, A, C, hdE, addE, mulE]; omega)
    · 
      simp only [Cond.Holds, hda, hdb, val_add, val_C] at hc'
      have hle : dk (nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez e))) ≤
          dk (nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex e))) := by
        rw [← ha, ← hb]; omega
      have hne' : nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex e)) ≠
          nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez e)) := by rw [← ha, ← hb]; exact hc
      obtain ⟨hRa, hAa, hanc1, hanc2⟩ := hH.tree.step H.asok endpt_dom endpt_dom hne' hle
      rw [← ha] at hRa hAa hanc1 hanc2
      have hg := hH.hgood e a hrel hRa hanc1 hanc2 (hmin a hRa hAa)
      refine assign_core c P hP67 hP68 hH hd σ hstd hl H.same 3 6 5 3 a (ez e) (ex e) H.l3 h6l h5l
        hzlt hxlt Rt hU hTI H.asok hRa hAa _ ?_
      intro μ'' hs'' hsame'' huf hAs e41 e42 e52
      obtain ⟨hI, hV⟩ := assign_post hH H 3 (Or.inl rfl) a (ez e) (ex e) hRa hAa hg hzlt hxlt
        (nua up (AsM c.m (2 * N + 1) σ.mem) (up a)) b (fun _ => ⟨rfl, rfl⟩)
        (fun h => absurd h (by norm_num))
        (fun _ => ⟨by rw [hH.tree.nua_ins_all H.asok hRa hAa, if_pos ha.symm],
          by rw [hH.tree.nua_ins_all H.asok hRa hAa, if_neg (by rw [← hb]; exact Ne.symm hc), ← hb]⟩)
        hj1 (fun h => absurd h (by omega)) μ'' hs'' hsame'' huf hAs e41 e42 e52
      exact ⟨⟨_, _, _, _, hI⟩, hV⟩
    · 
      simp only [Cond.Holds, hda, hdb, val_add, val_C, not_lt] at hc'
      have hle : dk (nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex e))) ≤
          dk (nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez e))) := by
        rw [← ha, ← hb]; omega
      have hne' : nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ez e)) ≠
          nua up (AsM c.m (2 * N + 1) σ.mem) (endpt Rs N (ex e)) := by
        rw [← ha, ← hb]; exact Ne.symm hc
      obtain ⟨hRb, hAb, hanc1, hanc2⟩ := hH.tree.step H.asok endpt_dom endpt_dom hne' hle
      rw [← hb] at hRb hAb hanc1 hanc2
      have hg := hH.hgood' e b hrel hRb hanc1 hanc2 (hmin b hRb hAb)
      refine assign_core c P hP67 hP68 hH hd σ hstd hl H.same 4 5 6 4 b (ex e) (ez e) H.l4 h5l h6l
        hxlt hzlt Rt hU hTI H.asok hRb hAb _ ?_
      intro μ'' hs'' hsame'' huf hAs e41 e42 e52
      obtain ⟨hI, hV⟩ := assign_post hH H 4 (Or.inr rfl) b (ex e) (ez e) hRb hAb hg hxlt hzlt
        a (nua up (AsM c.m (2 * N + 1) σ.mem) (up b)) (fun h => absurd h (by norm_num))
        (fun _ => ⟨rfl, rfl⟩)
        (fun _ => ⟨by rw [hH.tree.nua_ins_all H.asok hRb hAb, if_neg (by rw [← ha]; exact hc), ← ha],
          by rw [hH.tree.nua_ins_all H.asok hRb hAb, if_pos hb.symm]⟩)
        hj1 (fun h => absurd h (by omega)) μ'' hs'' hsame'' huf hAs e41 e42 e52
      exact ⟨⟨_, _, _, _, hI⟩, hV⟩
theorem UFI.of_init {K : ℕ} {ufp sz : ℕ → ℕ} (h : ∀ i ≤ K, ufp i = 0 ∧ sz i = 1) :
    UFI K ufp sz id := by
  refine ⟨fun i hi => hi, fun _ _ => rfl, fun i hi => by simp [(h i hi).1],
    fun i hi hu => absurd (h i hi).1 hu, fun i hi hu => absurd (h i hi).1 hu,
    fun i hi hu => absurd (h i hi).1 hu, fun i hi => by simp [(h i hi).2],
    fun i hi => by rw [(h i hi).2]; omega, ?_⟩
  intro r hr _
  rw [(h r hr).2]
  have : (Finset.range (K + 1)).filter (fun i => id i = r) = {r} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, id, Finset.mem_singleton]; omega
  rw [this, Finset.card_singleton]
def loopB : Stmt :=
  .seq (.set 7 (C 1)) (.seq (.set 2 (C 0)) (.seq (.set 3 (C 0)) (.seq (.set 4 (C 0))
    (.while (.lt (C 0) (V 7)) bodyL))))
theorem loop_spec (c : Ctx) (P : Program) (hP67 : P[67]? = some findB)
    (hP68 : P[68]? = some unionB) {N len : ℕ} {up dk : ℕ → ℕ}
    {Rs : ℕ → Prop} {ex ez L : ℕ → ℕ} {rel : ℕ → Prop} {keyLE : ℕ → ℕ → Prop}
    {Good : ℕ → ℕ → ℕ → Prop} :
    SpecP c P 2 loopB [(len : ℤ)]
      (fun μ => LoopH c N len up dk Rs ex ez L rel keyLE Good μ ∧
        (∀ i ≤ 2 * N + 1, arN c.m μ 44 i = 0 ∧ arN c.m μ 45 i = 1 ∧ arN c.m μ 46 i = i ∧
          arN c.m μ 52 i = 0) ∧
        (∀ i < 2 * N + 1, arN c.m μ 41 i ≤ 2 * N ∧ arN c.m μ 42 i ≤ 2 * N))
      (fun _ => (len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) + 20)
      (fun μ μ' _ => Same c [] ChRs (fun _ => False) μ μ' ∧
        (∀ i < 2 * N + 1, arN c.m μ' 41 i ≤ 2 * N ∧ arN c.m μ' 42 i ≤ 2 * N) ∧
        ∀ t, Rs t → (∃ e, rel e ∧ IncI up Rs N ex ez e t) →
          Good t (arN c.m μ' 41 t) (arN c.m μ' 42 t)) := by
  intro hargs d μ hd hstd ⟨hH, hinit, hori⟩
  have hB0 := c.B_nonneg
  have hlenB := hH.hlen
  have hl0 : ∀ x, 0 ≤ frame [0, (len : ℤ)] x ∧ frame [0, (len : ℤ)] x ≤ c.B :=
    frame_bnd _ (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> constructor <;> push_cast <;> omega) hB0
  have hPB0 : PB c.B ⟨frame [0, (len : ℤ)], μ⟩ := ⟨hl0, hstd.1⟩
  unfold loopB
  refine Ends.seq' 2 ((len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) + 18)
    (Ends.set' (sfe hPB0 _ rfl) (by decide) ?_) (by beta_reduce; omega)
  have hl1 := locs_update hl0 7 (v := ((1 : ℕ) : ℤ)) (by norm_num) (by have := c.B_ge; push_cast; omega)
  refine Ends.seq' 2 ((len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) + 16)
    (Ends.set' (safeC c _ 0 (by norm_num)) (by decide) ?_) (by omega)
  have hl2 := locs_update hl1 2 (v := ((0 : ℕ) : ℤ)) (by norm_num) (by omega)
  refine Ends.seq' 2 ((len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) + 14)
    (Ends.set' (safeC c _ 0 (by norm_num)) (by decide) ?_) (by omega)
  have hl3 := locs_update hl2 3 (v := ((0 : ℕ) : ℤ)) (by norm_num) (by omega)
  refine Ends.seq' 2 ((len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) + 12)
    (Ends.set' (safeC c _ 0 (by norm_num)) (by decide) ?_) (by omega)
  have hl4 := locs_update hl3 4 (v := ((0 : ℕ) : ℤ)) (by norm_num) (by omega)
  simp only [val_C]
  set l4 := Function.update (Function.update (Function.update (Function.update
    (frame [0, (len : ℤ)]) 7 ((1 : ℕ) : ℤ)) 2 ((0 : ℕ) : ℤ)) 3 ((0 : ℕ) : ℤ)) 4 ((0 : ℕ) : ℤ)
    with hl4def
  have hAs0 : ∀ i, ¬ AsM c.m (2 * N + 1) μ i := by
    rintro i ⟨hi, h1⟩; rw [(hinit i hi).2.2.2] at h1; exact absurd h1 (by norm_num)
  have hI0 : LInvAt c N len up Rs ex ez L Good μ ⟨l4, μ⟩ 0 0 0 1 := {
    std := hstd
    same := Same.refl c [] ChRs (fun _ => False) μ
    loc := hl4
    l1 := by simp [l4]
    l2 := by simp [l4]
    l3 := by simp [l4]
    l4 := by simp [l4]
    l7 := by simp [l4]
    jle := Nat.zero_le _
    gole := le_rfl
    go0 := fun h => absurd h (by norm_num)
    j0 := fun _ => rfl
    uf := by
      refine ⟨id, UFI.of_init (fun i hi => ⟨(hinit i hi).1, (hinit i hi).2.1⟩), ?_, ?_⟩
      · intro i hi; simp only [id]; rw [(hinit i hi).2.2.1, nua_self (hAs0 i)]
      · intro i _ j _ h; rw [nua_self (hAs0 i), nua_self (hAs0 j)] at h; exact h
    asg := fun i hi => by rw [(hinit i hi).2.2.2]; norm_num
    asok := fun i hi => absurd hi (hAs0 i)
    good := fun t ht => absurd ht (hAs0 t)
    oriB := hori
    cur := fun h => absurd h (by norm_num)
    cov := fun p hp => absurd hp (by omega) }
  refine Ends.whileV' (fun σ => ∃ j a b go, LInvAt c N len up Rs ex ez L Good μ σ j a b go)
    (LVf c N len) (2 * TF (2 * N + 1) + 300) ⟨0, 0, 0, 1, hI0⟩ ?_ ?_
  · rintro σ ⟨j, a, b, go, H⟩
    refine ⟨⟨safeC c σ 0 (by norm_num), trivial⟩, fun hc => ?_, fun hc => ?_⟩
    · simp only [Cond.Holds, val_C, val_V, H.l7] at hc
      have hgo : go = 1 := by have := H.gole; omega
      subst hgo
      exact body_ok c P hP67 hP68 hH (by omega) σ j a b H
    · simp only [Cond.Holds, val_C, val_V, H.l7, not_lt] at hc
      have hgo : go = 0 := by omega
      obtain ⟨hjl, hab⟩ := H.go0 hgo
      refine ⟨H.std, (H.loc 0).1, (H.loc 0).2, H.same, H.oriB, ?_⟩
      rintro t ht ⟨e, hrel, hinc⟩
      apply H.good
      obtain ⟨p, hp, rfl⟩ := hH.hcov e hrel
      by_cases hpj : p + 1 < j
      · exact H.cov p hpj t ht hinc
      · have hp' : p = j - 1 := by omega
        obtain ⟨-, -, ha, hb⟩ := H.cur (by omega)
        rw [← hp'] at ha hb
        have heq := ha.symm.trans (hab ▸ hb)
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hH.tree.done H.asok endpt_dom endpt_dom heq h1 h2
        · exact hH.tree.done H.asok endpt_dom endpt_dom heq.symm h1 h2
  · have hcard : ((Finset.range (2 * N + 2)).filter (fun i => arN c.m μ 52 i ≠ 1)).card ≤
        2 * N + 2 := (Finset.card_filter_le _ _).trans (by simp)
    have hV : LVf c N len ⟨l4, μ⟩ ≤ len + 2 * N + 3 := by
      have e2 : l4 2 = 0 := by simp [l4]
      have e7 : l4 7 = 1 := by simp [l4]
      unfold LVf; dsimp only; rw [e2, e7]
      have : ((0 : ℤ)).toNat = 0 := rfl
      have : ((1 : ℤ)).toNat = 1 := rfl
      omega
    have hc : (Cond.lt (C 0) (V 7)).cost = 3 := rfl
    have h1 : LVf c N len ⟨l4, μ⟩ + 1 ≤ len + 2 * N + 5 := by omega
    have h2 := Nat.mul_le_mul_right (2 * TF (2 * N + 1) + 300 + 3 + 1) h1
    rw [hc]
    have h3 : (len + 2 * N + 5) * (2 * TF (2 * N + 1) + 300 + 3 + 1) =
        (len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) := rfl
    rw [h3] at h2
    exact h2.trans (Nat.le_add_right _ _)
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open ForgetAlt BergeMatching.Core ForgetAlt.FA ForgetAlt.IKYA
section slots
variable {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ)
def Ed (e : ℕ) : Sym2 (ExtV (Fin (n0 x))) := s(eV (n0 x) (xu x e), eV (n0 x) (xv x e))
noncomputable def cdE (e i : ℕ) : ℕ :=
  (enatCode (dist (G0 x) (M0 x) (rho (G0 x) (M0 x) (Ed x e)) (eV (n0 x) i))).toNat
def kvF (N a b : ℕ) : ℕ := if a = 0 ∨ b = 0 then 4 * N + 2 else a + b - 1
def khF (a b : ℕ) : ℕ := if a = 0 ∨ b = 0 then 0 else max a b
noncomputable def kvE (e : ℕ) : ℕ := kvF (n0 x) (cdE x e (xu x e)) (cdE x e (xv x e))
noncomputable def khE (e : ℕ) : ℕ := khF (cdE x e (xu x e)) (cdE x e (xv x e))
def keyLE (e e' : ℕ) : Prop := kvE x e < kvE x e' ∨ (kvE x e = kvE x e' ∧ khE x e ≤ khE x e')
def treeI (e : ℕ) : Prop :=
  (RsI (G0 x) (M0 x) (xu x e) ∧ xu x e ≠ 2 * n0 x ∧ (arr (xu x e)).toNat = xv x e) ∨
  (RsI (G0 x) (M0 x) (xv x e) ∧ xv x e ≠ 2 * n0 x ∧ (arr (xv x e)).toNat = xu x e)
def relI (e : ℕ) : Prop :=
  e < mE x ∧ xp x e ∧ (RsI (G0 x) (M0 x) (xu x e) ∨ RsI (G0 x) (M0 x) (xv x e)) ∧ ¬ treeI x arr e
def GoodI (t o i : ℕ) : Prop :=
  IsMIE (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) s(eV (n0 x) o, eV (n0 x) i) ∧
  ¬ InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) o) ∧
  InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) i)
end slots
section lemmas
variable {n : ℕ} {x : AugInstance n} {arr : ℕ → ℤ}
theorem cdE_le (e i : ℕ) : cdE x e i ≤ 2 * n0 x + 1 := by
  unfold cdE
  have := enatCode_dist_le (G := G0 x) (M := M0 x) (rho (G0 x) (M0 x) (Ed x e)) (eV (n0 x) i)
  have := enatCode_nonneg (dist (G0 x) (M0 x) (rho (G0 x) (M0 x) (Ed x e)) (eV (n0 x) i))
  omega
theorem level_slot (e : ℕ) :
    (cdE x e (xu x e) = 0 ∨ cdE x e (xv x e) = 0 → level (G0 x) (M0 x) (Ed x e) = ⊤) ∧
    (cdE x e (xu x e) ≠ 0 → cdE x e (xv x e) ≠ 0 →
      level (G0 x) (M0 x) (Ed x e) =
        ((toLex (cdE x e (xu x e) + cdE x e (xv x e) - 1,
          max (cdE x e (xu x e)) (cdE x e (xv x e)) - 1) : ℕ ×ₗ ℕ) : WithTop (ℕ ×ₗ ℕ))) := by
  set ρ := rho (G0 x) (M0 x) (Ed x e)
  set dy := dist (G0 x) (M0 x) ρ (eV (n0 x) (xu x e))
  set dz := dist (G0 x) (M0 x) ρ (eV (n0 x) (xv x e))
  have hv : vlevelE (G0 x) (M0 x) (Ed x e) = dy + dz + 1 := vlevelE_mk _ _
  have hh : hlevelE (G0 x) (M0 x) (Ed x e) = max dy dz := hlevelE_mk _ _
  have cy : cdE x e (xu x e) = (enatCode dy).toNat := rfl
  have cz : cdE x e (xv x e) = (enatCode dz).toNat := rfl
  constructor
  · intro h
    apply level_of_top
    rw [hv]
    rcases h with h | h
    · rw [cy] at h
      have : dy = ⊤ := by
        rw [← enatCode_eq_zero]; have := enatCode_nonneg dy; omega
      rw [this]; simp
    · rw [cz] at h
      have : dz = ⊤ := by
        rw [← enatCode_eq_zero]; have := enatCode_nonneg dz; omega
      rw [this]; simp
  · intro h1 h2
    have hy : dy ≠ ⊤ := by intro h; rw [cy, h, enatCode_top] at h1; exact h1 rfl
    have hz : dz ≠ ⊤ := by intro h; rw [cz, h, enatCode_top] at h2; exact h2 rfl
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hy
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hz
    have hva : vlevelE (G0 x) (M0 x) (Ed x e) = ((a + b + 1 : ℕ) : ℕ∞) := by
      rw [hv, ← ha, ← hb]; push_cast; ring
    have hha : hlevelE (G0 x) (M0 x) (Ed x e) = ((max a b : ℕ) : ℕ∞) := by
      rw [hh, ← ha, ← hb]; push_cast; rfl
    have ecy : cdE x e (xu x e) = a + 1 := by rw [cy, ← ha, enatCode_coe]; omega
    have ecz : cdE x e (xv x e) = b + 1 := by rw [cz, ← hb, enatCode_coe]; omega
    rw [level_of_ne_top (by rw [hva]; exact ENat.coe_ne_top _), hva, hha, ENat.toNat_natCast,
      ENat.toNat_natCast, ecy, ecz]
    have e1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
    have e2 : max (a + 1) (b + 1) - 1 = max a b := by omega
    rw [e1, e2]
theorem level_mono {e e' : ℕ} (h : keyLE x e e') :
    level (G0 x) (M0 x) (Ed x e) ≤ level (G0 x) (M0 x) (Ed x e') := by
  have b1 := cdE_le (x := x) e (xu x e)
  have b2 := cdE_le (x := x) e (xv x e)
  have b3 := cdE_le (x := x) e' (xu x e')
  have b4 := cdE_le (x := x) e' (xv x e')
  obtain ⟨t1, f1⟩ := level_slot (x := x) e
  obtain ⟨t2, f2⟩ := level_slot (x := x) e'
  unfold keyLE kvE khE kvF khF at h
  by_cases h2 : cdE x e' (xu x e') = 0 ∨ cdE x e' (xv x e') = 0
  · rw [t2 h2]; exact le_top
  · have h1 : ¬ (cdE x e (xu x e) = 0 ∨ cdE x e (xv x e) = 0) := by
      intro h1; simp only [if_pos h1, if_neg h2] at h; omega
    simp only [if_neg h1, if_neg h2] at h
    push Not at h1 h2
    rw [f1 h1.1 h1.2, f2 h2.1 h2.2, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
    rcases h with h | ⟨h, h'⟩
    · left; omega
    · right; constructor <;> omega
end lemmas
section tree
variable {n : ℕ} {x : AugInstance n} {arr : ℕ → ℤ}
theorem treeI_iff (hb : ∀ i < 2 * n0 x + 1, 0 ≤ arr i ∧ arr i ≤ 2 * n0 x) {e : ℕ}
    (hu : xu x e < 2 * n0 x + 1) (hv : xv x e < 2 * n0 x + 1) :
    IsTreeEdge (G0 x) (M0 x) (parOf (n0 x) arr) (Ed x e) ↔ treeI x arr e := by
  constructor
  · rintro ⟨v, hvf, hvr, hE⟩
    obtain ⟨j, hj, rfl⟩ := exists_eV v
    have hjf : j ≠ 2 * n0 x := by rintro rfl; exact hvf eV_f
    rw [parOf_eV hb hj] at hE
    have hp := hb j hj
    have hpl : (arr j).toNat < 2 * n0 x + 1 := by omega
    unfold Ed at hE
    rcases Sym2.eq_iff.1 hE with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := eV_inj hu hj h1
      have e2 := eV_inj hv hpl h2
      left; subst e1; exact ⟨⟨hj, hvr⟩, hjf, e2.symm⟩
    · have e1 := eV_inj hu hpl h1
      have e2 := eV_inj hv hj h2
      right; subst e2; exact ⟨⟨hj, hvr⟩, hjf, e1.symm⟩
  · rintro (⟨hr, hf, hp⟩ | ⟨hr, hf, hp⟩)
    · refine ⟨eV (n0 x) (xu x e), by rw [ne_eq, eV_eq_f hu]; exact hf, hr.2, ?_⟩
      rw [parOf_eV hb hu, hp]; rfl
    · refine ⟨eV (n0 x) (xv x e), by rw [ne_eq, eV_eq_f hv]; exact hf, hr.2, ?_⟩
      rw [parOf_eV hb hv, hp]; unfold Ed; exact Sym2.eq_swap
variable (hext : M_extRep) (hx : x.Valid)
  (hb : ∀ i < 2 * n0 x + 1, 0 ≤ arr i ∧ arr i ≤ 2 * n0 x) (hT : IsABT (G0 x) (M0 x) (parOf (n0 x) arr))
include hext hx hb hT
theorem slot_bounds {e : ℕ} (he : e < mE x) (hp : xp x e) :
    xu x e < 2 * n0 x + 1 ∧ xv x e < 2 * n0 x + 1 := by
  obtain ⟨h1, h2, -⟩ := (hext x hx).2.1 e he hp
  exact ⟨h1, h2⟩
theorem good_of_slot {e t : ℕ} (hrel : relI x arr e) (ht : RsI (G0 x) (M0 x) t)
    (h1 : Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) (xu x e)))
    (h2 : ¬ Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) (xv x e))) :
    IsIncoming (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (Ed x e) ∧
    ¬ InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) (xv x e)) ∧
    InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) (xu x e)) := by
  obtain ⟨he, hp, -, htr⟩ := hrel
  obtain ⟨hu, hv⟩ := slot_bounds hext hx hb hT he hp
  have hin : InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) (xu x e)) :=
    (inSub_iff_endpt hb hT ht hu).2 h1
  have hout : ¬ InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) (xv x e)) :=
    fun h => h2 ((inSub_iff_endpt hb hT ht hv).1 h)
  refine ⟨⟨?_, fun h => htr ((treeI_iff hb hu hv).1 h), eV (n0 x) (xv x e), eV (n0 x) (xu x e),
    Sym2.eq_swap, hout, hin⟩, hout, hin⟩
  unfold Ed
  rw [SimpleGraph.mem_edgeSet]
  exact ((hext x hx).1 _ _ hu hv).2 ⟨e, he, hp, Or.inl ⟨rfl, rfl⟩⟩
theorem slot_of_incoming {t : ℕ} (htl : t < 2 * n0 x + 1) {E : Sym2 (ExtV (Fin (n0 x)))}
    (h : IsIncoming (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) E) :
    RsI (G0 x) (M0 x) t ∧ ∃ e, relI x arr e ∧ Ed x e = E ∧
      IncI (upI (n0 x) arr) (RsI (G0 x) (M0 x)) (n0 x) (xu x) (xv x) e t := by
  obtain ⟨hE, hnt, y0, z0, rfl, hy0, hz0⟩ := h
  obtain ⟨i0, hi0, rfl⟩ := exists_eV y0
  obtain ⟨j0, hj0, rfl⟩ := exists_eV z0
  have hTr := treeH hb hT
  obtain ⟨hRj, k, hk⟩ := (inSub_iff hb hT htl hj0).1 hz0
  have hRt : RsI (G0 x) (M0 x) t := by
    have hd := hTr.dom_iter (Or.inl hRj) k
    rw [hk] at hd
    rcases hd with hd | hd
    · exact hd
    · omega
  refine ⟨hRt, ?_⟩
  rw [SimpleGraph.mem_edgeSet] at hE
  obtain ⟨e, he, hp, hor⟩ := ((hext x hx).1 _ _ hi0 hj0).1 hE
  have hu := (slot_bounds hext hx hb hT he hp).1
  have hv := (slot_bounds hext hx hb hT he hp).2
  have hz' := (inSub_iff_endpt hb hT hRt hj0).1 hz0
  have hy' : ¬ Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) i0) :=
    fun h' => hy0 ((inSub_iff_endpt hb hT hRt hi0).2 h')
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hEd : Ed x e = s(eV (n0 x) i0, eV (n0 x) j0) := by unfold Ed; rw [h1, h2]
    refine ⟨e, ⟨he, hp, Or.inr (h2 ▸ hRj), fun htr => hnt ?_⟩, hEd, Or.inr ⟨h2 ▸ hz', h1 ▸ hy'⟩⟩
    rw [← hEd]; exact (treeI_iff hb hu hv).2 htr
  · have hEd : Ed x e = s(eV (n0 x) i0, eV (n0 x) j0) := by
      unfold Ed; rw [h1, h2]; exact Sym2.eq_swap
    refine ⟨e, ⟨he, hp, Or.inl (h1 ▸ hRj), fun htr => hnt ?_⟩, hEd, Or.inl ⟨h1 ▸ hz', h2 ▸ hy'⟩⟩
    rw [← hEd]; exact (treeI_iff hb hu hv).2 htr
theorem hgood_of {e t : ℕ} (hrel : relI x arr e) (ht : RsI (G0 x) (M0 x) t)
    (h1 : Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) (xu x e)))
    (h2 : ¬ Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) (xv x e)))
    (hmin : ∀ e', relI x arr e' →
      IncI (upI (n0 x) arr) (RsI (G0 x) (M0 x)) (n0 x) (xu x) (xv x) e' t → keyLE x e e') :
    GoodI x arr t (xv x e) (xu x e) := by
  obtain ⟨hinc, hout, hin⟩ := good_of_slot hext hx hb hT hrel ht h1 h2
  have hsw : s(eV (n0 x) (xv x e), eV (n0 x) (xu x e)) = Ed x e := Sym2.eq_swap
  refine ⟨⟨hsw ▸ hinc, fun E hE => ?_⟩, hout, hin⟩
  obtain ⟨-, e', hrel', rfl, hinc'⟩ := slot_of_incoming hext hx hb hT ht.1 hE
  rw [hsw]; exact level_mono (hmin e' hrel' hinc')
theorem hgood_of' {e t : ℕ} (hrel : relI x arr e) (ht : RsI (G0 x) (M0 x) t)
    (h1 : Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) (xv x e)))
    (h2 : ¬ Anc (upI (n0 x) arr) t (endpt (RsI (G0 x) (M0 x)) (n0 x) (xu x e)))
    (hmin : ∀ e', relI x arr e' →
      IncI (upI (n0 x) arr) (RsI (G0 x) (M0 x)) (n0 x) (xu x) (xv x) e' t → keyLE x e e') :
    GoodI x arr t (xu x e) (xv x e) := by
  obtain ⟨he, hp, hr, htr⟩ := hrel
  obtain ⟨hu, hv⟩ := slot_bounds hext hx hb hT he hp
  have hin : InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) (xv x e)) :=
    (inSub_iff_endpt hb hT ht hv).2 h1
  have hout : ¬ InSubtree (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (eV (n0 x) (xu x e)) :=
    fun h => h2 ((inSub_iff_endpt hb hT ht hu).1 h)
  have hinc : IsIncoming (G0 x) (M0 x) (parOf (n0 x) arr) (eV (n0 x) t) (Ed x e) := by
    refine ⟨?_, fun h => htr ((treeI_iff hb hu hv).1 h), eV (n0 x) (xu x e), eV (n0 x) (xv x e),
      rfl, hout, hin⟩
    unfold Ed
    rw [SimpleGraph.mem_edgeSet]
    exact ((hext x hx).1 _ _ hu hv).2 ⟨e, he, hp, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨hinc, fun E hE => ?_⟩, hout, hin⟩
  obtain ⟨-, e', hrel', rfl, hinc'⟩ := slot_of_incoming hext hx hb hT ht.1 hE
  exact level_mono (hmin e' hrel' hinc')
end tree
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA ForgetAlt BergeMatching.Core
theorem hdr_same {c : Ctx} {rs : List ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] rs (fun _ => False) μ μ')
    (a : ℕ) (ha : a < 200) : μ' a = μ a := Same.hdr_eq h ha
def init2B : Stmt :=
  forL 1 (C 0) (addE (mulE (C 2) (hdE 5)) (C 2))
    (.seq (wr 44 (V 1) (C 0)) (.seq (wr 45 (V 1) (C 1)) (.seq (wr 46 (V 1) (V 1)) (wr 52 (V 1) (C 0)))))
theorem init2_spec (c : Ctx) (P : Program) (N : ℕ) (hK : ((2 * N + 2 : ℕ) : ℤ) ≤ c.B) :
    SpecP c P 0 init2B [] (fun μ => μ 5 = N) (fun _ => 60 * (2 * N + 2) + 20)
      (fun μ μ' _ => Same c [] [44, 45, 46, 52] (fun _ => False) μ μ' ∧
        ∀ i ≤ 2 * N + 1, arN c.m μ' 44 i = 0 ∧ arN c.m μ' 45 i = 1 ∧ arN c.m μ' 46 i = i ∧
          arN c.m μ' 52 i = 0) := by
  intro _ d μ _ hstd h5
  have hB0 := c.B_nonneg
  have hB := c.B_ge
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ Std c σ.mem ∧
      Same c [] [44, 45, 46, 52] (fun _ => False) μ σ.mem ∧
      ∀ i < j, arN c.m σ.mem 44 i = 0 ∧ arN c.m σ.mem 45 i = 1 ∧ arN c.m σ.mem 46 i = i ∧
        arN c.m σ.mem 52 i = 0
  have hl0 : ∀ x, 0 ≤ frame [0] x ∧ frame [0] x ≤ c.B := fun x => by simp [frame_zero, hB0]
  refine Ends.forL' 0 (2 * N + 2) (Nat.zero_le _) I (fun _ => 40) (safeC c _ 0 (by norm_num))
    (by simp) ⟨by simp, by simp [frame_zero], locs_update hl0 1 le_rfl hB0, hstd,
      Same.refl _ _ _ _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ ?_ ?_ ?_ ?_ ?_
  · rintro j σ - - ⟨h1, -, hl, hs, hsame, -⟩
    refine ⟨h1, sfe ⟨hl, hs.1⟩ _ rfl, ?_⟩
    simp only [val_add, val_mul, val_C, val_hdE]
    rw [hdr_same hsame 5 (by norm_num), h5]; push_cast; ring
  · intro j σ _ hj _; exact c.small_word (by push_cast at hK ⊢; omega)
  · rintro j σ - hj ⟨h1, h0, hl, hs, hsame, hdone⟩
    have hjB : (j : ℤ) ≤ c.B := by push_cast at hK; omega
    have hPB : PB c.B σ := ⟨hl, hs.1⟩
    unfold wr
    refine Ends.seq' 10 30 ?_ (by omega)
    refine Ends.wr (r := 44) (i := j) hPB hs.2 (by norm_num) rfl rfl (by simp [h1]) hjB
      (by decide) ?_
    simp only [val_C, Nat.cast_zero]
    set μa := Function.update σ.mem (cell c.m 44 j) 0 with hμa
    have hsa : Std c μa := Std.store_arr hs le_rfl hB0
    refine Ends.seq' 10 20 ?_ (by omega)
    refine Ends.wr (r := 45) (i := j) (σ := ⟨σ.loc, μa⟩) ⟨hl, hsa.1⟩ hsa.2 (by norm_num) rfl rfl
      (by simp [h1]) hjB (by decide) ?_
    simp only [val_C, Nat.cast_one]
    set μb := Function.update μa (cell c.m 45 j) 1 with hμb
    have hsb : Std c μb := Std.store_arr hsa (by norm_num) (by omega)
    refine Ends.seq' 10 10 ?_ (by omega)
    refine Ends.wr (r := 46) (i := j) (σ := ⟨σ.loc, μb⟩) ⟨hl, hsb.1⟩ hsb.2 (by norm_num) rfl rfl
      (by simp [h1]) hjB (by decide) ?_
    simp only [val_V, h1]
    set μc := Function.update μb (cell c.m 46 j) (j : ℤ) with hμc
    have hsc : Std c μc := Std.store_arr hsb (by positivity) hjB
    refine Ends.wr (r := 52) (i := j) (σ := ⟨σ.loc, μc⟩) ⟨hl, hsc.1⟩ hsc.2 (by norm_num) rfl rfl
      (by simp [h1]) hjB (by decide) ?_
    simp only [val_C, Nat.cast_zero]
    set μd := Function.update μc (cell c.m 52 j) 0 with hμd
    have hsd : Std c μd := Std.store_arr hsc le_rfl hB0
    refine ⟨h1, ⟨by simp, by simp [h0], locs_update hl 1 (by positivity) (by push_cast at hK ⊢; omega),
      hsd, ?_, ?_⟩⟩
    · rw [hμd, hμc, hμb, hμa]
      exact hsame.trans ((((Same.store_arr (r := 44) (i := j) (by simp) _ _).trans
        (Same.store_arr (r := 45) (i := j) (by simp) _ _)).trans
        (Same.store_arr (r := 46) (i := j) (by simp) _ _)).trans
        (Same.store_arr (r := 52) (i := j) (by simp) _ _))
    · intro i hi
      have e44 : arN c.m μd 44 = Function.update (arN c.m σ.mem 44) j 0 := by
        rw [hμd, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμc,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa, arN_upd_same]; rfl
      have e45 : arN c.m μd 45 = Function.update (arN c.m σ.mem 45) j 1 := by
        rw [hμd, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμc,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb, arN_upd_same, hμa,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; rfl
      have e46 : arN c.m μd 46 = Function.update (arN c.m σ.mem 46) j j := by
        rw [hμd, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμc, arN_upd_same,
          hμb, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; simp
      have e52 : arN c.m μd 52 = Function.update (arN c.m σ.mem 52) j 0 := by
        rw [hμd, arN_upd_same, hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
          hμb, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; rfl
      rw [e44, e45, e46, e52]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Function.update_of_ne hij]; exact hdone i (by omega)
  · rintro σ ⟨-, h0, hl, hs, hsame, hdone⟩
    exact ⟨hs, by rw [h0], by rw [h0]; exact hB0, hsame, fun i hi => hdone i (by omega)⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost, addE, mulE, hdE]
    omega
def init1Body : Stmt :=
  .seq (.set 2 (rdE 16 (V 1))) (.seq (.set 3 (rdE 17 (V 1)))
  (.seq (.ite (.eq (V 2) (C 0)) (.set 4 (V 3)) (.ite (.eq (V 3) (C 0)) (.set 4 (V 2))
      (.ite (.lt (V 2) (V 3)) (.set 4 (V 2)) (.set 4 (V 3)))))
  (.seq (wr 43 (V 1) (V 4)) (.seq (wr 41 (V 1) (C 0)) (wr 42 (V 1) (C 0))))))
def init1B : Stmt :=
  .seq (forL 1 (C 0) (addE (mulE (C 2) (hdE 5)) (C 1)) init1Body) (wr 43 vtE (C 0))
theorem init1_spec (c : Ctx) (P : Program) (N : ℕ) (G : SimpleGraph (Fin N)) (M : G.Subgraph)
    (hK : ((2 * N + 2 : ℕ) : ℤ) ≤ c.B) :
    SpecP c P 0 init1B []
      (fun μ => μ 5 = N ∧ ∀ i < 2 * N + 1,
        ar c.m μ 16 i = enatCode (dist G M .even (eV N i)) ∧
        ar c.m μ 17 i = enatCode (dist G M .odd (eV N i)))
      (fun _ => 100 * (2 * N + 1) + 40)
      (fun μ μ' _ => Same c [] [41, 42, 43] (fun _ => False) μ μ' ∧
        (∀ i < 2 * N + 1, arN c.m μ' 43 i = (enatCode (distA G M (eV N i))).toNat ∧
          arN c.m μ' 41 i = 0 ∧ arN c.m μ' 42 i = 0) ∧ arN c.m μ' 43 (2 * N + 1) = 0) := by
  intro _ d μ _ hstd ⟨h5, hde⟩
  have hB0 := c.B_nonneg
  have hB := c.B_ge
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ Std c σ.mem ∧
      Same c [] [41, 42, 43] (fun _ => False) μ σ.mem ∧
      ∀ i < j, arN c.m σ.mem 43 i = (enatCode (distA G M (eV N i))).toNat ∧
        arN c.m σ.mem 41 i = 0 ∧ arN c.m σ.mem 42 i = 0
  have hl0 : ∀ x, 0 ≤ frame [0] x ∧ frame [0] x ≤ c.B := fun x => by simp [frame_zero, hB0]
  refine Ends.seq' (100 * (2 * N + 1) + 20) 20 ?_ (by beta_reduce; omega)
  refine Ends.forL' 0 (2 * N + 1) (Nat.zero_le _) I (fun _ => 80) (safeC c _ 0 (by norm_num))
    (by simp) ⟨by simp, by simp [frame_zero], locs_update hl0 1 le_rfl hB0, hstd,
      Same.refl _ _ _ _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ ?_ ?_ ?_ ?_ ?_
  · rintro j σ - - ⟨h1, -, hl, hs, hsame, -⟩
    refine ⟨h1, sfe ⟨hl, hs.1⟩ _ rfl, ?_⟩
    simp only [val_add, val_mul, val_C, val_hdE]
    rw [hdr_same hsame 5 (by norm_num), h5]; push_cast; ring
  · intro j σ _ hj _; exact c.small_word (by push_cast at hK ⊢; omega)
  · rintro j σ - hj ⟨h1, h0, hl, hs, hsame, hdone⟩
    have hjB : (j : ℤ) ≤ c.B := by push_cast at hK; omega
    have hPB : PB c.B σ := ⟨hl, hs.1⟩
    have h16 : ar c.m σ.mem 16 j = enatCode (dist G M .even (eV N j)) := by
      rw [Same.ar_eq hsame (by norm_num) (by decide)]; exact (hde j hj).1
    have h17 : ar c.m σ.mem 17 j = enatCode (dist G M .odd (eV N j)) := by
      rw [Same.ar_eq hsame (by norm_num) (by decide)]; exact (hde j hj).2
    have hcode := enatCode_distA (G := G) (M := M) (eV N j)
    set A0 := enatCode (dist G M .even (eV N j))
    set B0 := enatCode (dist G M .odd (eV N j))
    have hA0 : 0 ≤ A0 := enatCode_nonneg _
    have hB0' : 0 ≤ B0 := enatCode_nonneg _
    unfold init1Body
    refine Ends.seq' 10 70 (Ends.set' (sfe hPB _ rfl) (by decide) ?_) (by omega)
    rw [rd_val hs.2 16 (V 1) j (by simp [h1]), h16]
    have hl2 := locs_update hl 2 hA0 (by rw [← h16]; exact ar_le hs _ _)
    refine Ends.seq' 10 60 (Ends.set' (sfe (σ := ⟨Function.update σ.loc 2 A0, σ.mem⟩) ⟨hl2, hs.1⟩ _ rfl)
      (by decide) ?_) (by omega)
    rw [rd_val (σ := ⟨Function.update σ.loc 2 A0, σ.mem⟩) hs.2 17 (V 1) j (by simp [h1]), h17]
    have hl3 := locs_update hl2 3 hB0' (by rw [← h17]; exact ar_le hs _ _)
    set σ3 : State := ⟨Function.update (Function.update σ.loc 2 A0) 3 B0, σ.mem⟩ with hσ3
    have h32 : σ3.loc 2 = A0 := by simp [σ3]
    have h33 : σ3.loc 3 = B0 := by simp [σ3]
    have hPB3 : PB c.B σ3 := ⟨hl3, hs.1⟩
    refine Ends.seqR (fun σ' => σ'.mem = σ.mem ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧
        σ'.loc 4 = enatCode (distA G M (eV N j)) ∧ ∀ x, x ≠ 4 → σ'.loc x = σ3.loc x)
      (T₁ := 20) (T₂ := 40) ?_ ?_ (by omega)
    · refine Ends.ite' 15 (sfc hPB3 _ rfl) (fun hc => ?_) (fun hc => ?_) (by decide)
      · simp only [Cond.Holds, val_V, val_C, h32, Nat.cast_zero] at hc
        refine Ends.set' trivial (by decide) ⟨rfl, locs_update hl3 4 (hl3 3).1 (hl3 3).2, ?_,
          fun x hx => by simp [hx]⟩
        simp only [Function.update_self, val_V, h33, hcode, if_pos hc]
      · simp only [Cond.Holds, val_V, val_C, h32, Nat.cast_zero] at hc
        refine Ends.ite' 10 (sfc hPB3 _ rfl) (fun hc' => ?_) (fun hc' => ?_) (by decide)
        · simp only [Cond.Holds, val_V, val_C, h33, Nat.cast_zero] at hc'
          refine Ends.set' trivial (by decide) ⟨rfl, locs_update hl3 4 (hl3 2).1 (hl3 2).2, ?_,
            fun x hx => by simp [hx]⟩
          simp only [Function.update_self, val_V, h32, hcode, if_neg hc, if_pos hc']
        · simp only [Cond.Holds, val_V, val_C, h33, Nat.cast_zero] at hc'
          refine Ends.ite' 5 (sfc hPB3 _ rfl) (fun hc'' => ?_) (fun hc'' => ?_) (by decide)
          · simp only [Cond.Holds, val_V, h32, h33] at hc''
            refine Ends.set' trivial (by decide) ⟨rfl, locs_update hl3 4 (hl3 2).1 (hl3 2).2, ?_,
              fun x hx => by simp [hx]⟩
            simp only [Function.update_self, val_V, h32, hcode, if_neg hc, if_neg hc', if_pos hc'']
          · simp only [Cond.Holds, val_V, h32, h33] at hc''
            refine Ends.set' trivial (by decide) ⟨rfl, locs_update hl3 4 (hl3 3).1 (hl3 3).2, ?_,
              fun x hx => by simp [hx]⟩
            simp only [Function.update_self, val_V, h33, hcode, if_neg hc, if_neg hc', if_neg hc'']
    rintro σ4 ⟨hm4, hl4, h44, h4o⟩
    have hPB4 : PB c.B σ4 := ⟨hl4, hm4 ▸ hs.1⟩
    have h41 : σ4.loc 1 = j := by rw [h4o 1 (by norm_num)]; simp [σ3, h1]
    have hcB : enatCode (distA G M (eV N j)) ≤ c.B := by rw [← h44]; exact (hl4 4).2
    have hc0 : 0 ≤ enatCode (distA G M (eV N j)) := enatCode_nonneg _
    unfold wr
    refine Ends.seq' 10 30 ?_ (by omega)
    refine Ends.wr (r := 43) (i := j) hPB4 (hm4 ▸ hs.2) (by norm_num) rfl rfl (by simp [h41]) hjB
      (by decide) ?_
    simp only [val_V, h44]
    set μa := Function.update σ4.mem (cell c.m 43 j) (enatCode (distA G M (eV N j))) with hμa
    have hsa : Std c μa := Std.store_arr (hm4 ▸ hs) hc0 hcB
    refine Ends.seq' 10 20 ?_ (by omega)
    refine Ends.wr (r := 41) (i := j) (σ := ⟨σ4.loc, μa⟩) ⟨hl4, hsa.1⟩ hsa.2 (by norm_num) rfl rfl
      (by simp [h41]) hjB (by decide) ?_
    simp only [val_C, Nat.cast_zero]
    set μb := Function.update μa (cell c.m 41 j) 0 with hμb
    have hsb : Std c μb := Std.store_arr hsa le_rfl hB0
    refine Ends.wr (r := 42) (i := j) (σ := ⟨σ4.loc, μb⟩) ⟨hl4, hsb.1⟩ hsb.2 (by norm_num) rfl rfl
      (by simp [h41]) hjB (by decide) ?_
    simp only [val_C, Nat.cast_zero]
    set μc := Function.update μb (cell c.m 42 j) 0 with hμc
    have hsc : Std c μc := Std.store_arr hsb le_rfl hB0
    refine ⟨h41, ⟨by simp, ?_, locs_update hl4 1 (by positivity) (by push_cast at hK ⊢; omega),
      hsc, ?_, ?_⟩⟩
    · dsimp only; rw [Function.update_of_ne (by norm_num), h4o 0 (by norm_num)]; simp [σ3, h0]
    · rw [hμc, hμb, hμa, hm4]
      exact hsame.trans (((Same.store_arr (r := 43) (i := j) (by simp) _ _).trans
        (Same.store_arr (r := 41) (i := j) (by simp) _ _)).trans
        (Same.store_arr (r := 42) (i := j) (by simp) _ _))
    · intro i hi
      have e43 : arN c.m μc 43 = Function.update (arN c.m σ.mem 43) j
          (enatCode (distA G M (eV N j))).toNat := by
        rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb,
          arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa, arN_upd_same, hm4]
      have e41 : arN c.m μc 41 = Function.update (arN c.m σ.mem 41) j 0 := by
        rw [hμc, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμb, arN_upd_same,
          hμa, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hm4]; rfl
      have e42 : arN c.m μc 42 = Function.update (arN c.m σ.mem 42) j 0 := by
        rw [hμc, arN_upd_same, hμb, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
          hμa, arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hm4]; rfl
      rw [e43, e41, e42]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Function.update_of_ne hij]; exact hdone i (by omega)
  · rintro σ ⟨-, h0, hl, hs, hsame, hdone⟩
    refine Ends.wr (r := 43) (i := 2 * N + 1) ⟨hl, hs.1⟩ hs.2 (by norm_num) rfl rfl ?_
      (by push_cast at hK ⊢; omega) (by decide) ?_
    · simp only [vtE, val_add, val_mul, val_C, val_hdE]
      rw [hdr_same hsame 5 (by norm_num), h5]; push_cast; ring
    · refine ⟨Std.store_arr hs le_rfl hB0, by simp [h0], by simp [h0, hB0], ?_, ?_, ?_⟩
      · exact hsame.trans (Same.store_arr (r := 43) (by simp) _ _)
      · intro i hi
        obtain ⟨a1, a2, a3⟩ := hdone i hi
        refine ⟨?_, ?_, ?_⟩
        · rw [arN_upd_same, Function.update_of_ne (by omega)]; exact a1
        · rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; exact a2
        · rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; exact a3
      · rw [arN_upd_same]; simp
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost, addE, mulE, hdE]
    omega
end ForgetAlt.FA.MIE
end


