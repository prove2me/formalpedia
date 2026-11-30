-- Prove2me | Definitions.hex_92.hex_17.Def_EvenCycleListing723_RAM_P_Fam
-- name    : EvenCycleListing723_RAM_P_Fam
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:45:20.800956+00:00
-- url     : https://prove2.me/theorems/921758d1-eb85-553f-8e13-bc0c4c4928ac
-- title:
--   Proofs: construction of the coloring family table
-- statement:
--   The recursive enumeration fills row $c$ of the color table with the coloring of the $c$-th digit vector in mixed radix.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECL
open Light

/-! ## Mixed-radix arithmetic -/

theorem fam_blk_succ (kk L j : ℕ) (hj : j < nDig kk) : blk kk L j = base kk L j * blk kk L (j + 1) := by
  unfold blk; rw [Finset.prod_eq_prod_Ico_succ_bot hj]

theorem fam_blk1_succ (kk L j : ℕ) (hj : j < nDig kk) :
    blk1 kk L j = (base kk L j + 1) * blk1 kk L (j + 1) := by
  unfold blk1; rw [Finset.prod_eq_prod_Ico_succ_bot hj]

theorem fam_blk_ge (kk L j : ℕ) (hj : nDig kk ≤ j) : blk kk L j = 1 := by
  unfold blk; rw [Finset.Ico_eq_empty (by omega)]; rfl

theorem fam_blk1_ge (kk L j : ℕ) (hj : nDig kk ≤ j) : blk1 kk L j = 1 := by
  unfold blk1; rw [Finset.Ico_eq_empty (by omega)]; rfl

theorem fam_blk1_pos (kk L j : ℕ) : 0 < blk1 kk L j := by
  unfold blk1; exact Finset.prod_pos (fun i _ => by omega)

theorem fam_blk_zero (kk L : ℕ) : blk kk L 0 = L ^ (sC kk - 1) * sC kk ^ (2 ^ (sC kk - 1)) := by
  unfold blk
  rw [← Finset.range_eq_Ico, nDig, Finset.prod_range_add]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => L), Finset.prod_const, Finset.card_range]
    intro i hi; simp only [Finset.mem_range] at hi; simp [base, hi]
  · rw [Finset.prod_congr rfl (g := fun _ => sC kk), Finset.prod_const, Finset.card_range]
    intro i _; simp [base]

/-- `blk (j+1) = (∏ Ico (j+1) i) * base i * blk (i+1)` for `j < i < nDig`. -/
theorem fam_blk_split (kk L j i : ℕ) (hji : j < i) (hi : i < nDig kk) :
    blk kk L (j + 1) = (∏ l ∈ Finset.Ico (j + 1) i, base kk L l) * base kk L i * blk kk L (i + 1) := by
  unfold blk
  rw [← Finset.prod_Ico_consecutive _ (show j + 1 ≤ i by omega) (show i ≤ nDig kk by omega),
    Finset.prod_eq_prod_Ico_succ_bot hi]
  ring

theorem fam_extend_split (kk L : ℕ) (d : ℕ → ℕ) (j d' t' : ℕ) (hj : j < nDig kk)
    (hd' : d' < base kk L j) (ht' : t' < blk kk L (j + 1)) :
    ∀ i < nDig kk, extend kk L d j (d' * blk kk L (j + 1) + t') i =
      extend kk L (Function.update d j d') (j + 1) t' i := by
  intro i hi
  unfold extend
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h, if_pos (by omega), Function.update_of_ne (by omega)]
  · subst h
    rw [if_neg (by omega), if_pos (by omega), Function.update_self]
    have hb : 0 < blk kk L (i + 1) := by omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt ht', Nat.zero_add,
      Nat.mod_eq_of_lt hd']
  · rw [if_neg (by omega), if_neg (by omega)]
    have hb : 0 < blk kk L (i + 1) := by
      rcases Nat.eq_zero_or_pos (blk kk L (i + 1)) with h0 | h0
      · rw [fam_blk_split kk L j i h hi, h0] at ht'; simp at ht'
      · exact h0
    rw [fam_blk_split kk L j i h hi,
      show d' * ((∏ l ∈ Finset.Ico (j + 1) i, base kk L l) * base kk L i * blk kk L (i + 1)) + t'
        = t' + (d' * (∏ l ∈ Finset.Ico (j + 1) i, base kk L l) * base kk L i) * blk kk L (i + 1) by ring,
      Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right]

/-! ## Colors -/

/-- Partial key: bits of `v` at positions `d 0, …, d (i-1)`. -/
def famKey (d : ℕ → ℕ) (v i : ℕ) : ℕ := ∑ l ∈ Finset.range i, if Nat.testBit v (d l) then 2 ^ l else 0

theorem fam_key_lt (d : ℕ → ℕ) (v : ℕ) : ∀ i, famKey d v i < 2 ^ i := by
  intro i
  induction i with
  | zero => simp [famKey]
  | succ i ih =>
    unfold famKey at *
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

theorem fam_key_succ (d : ℕ → ℕ) (v i : ℕ) :
    famKey d v (i + 1) = famKey d v i + (if Nat.testBit v (d i) then 1 else 0) * 2 ^ i := by
  unfold famKey; rw [Finset.sum_range_succ]; split_ifs <;> simp

theorem fam_colorOf_eq (kk : ℕ) (d : ℕ → ℕ) (v : ℕ) :
    colorOf kk d v = d (sC kk - 1 + famKey d v (sC kk - 1)) := rfl

theorem fam_key_congr (d₁ d₂ : ℕ → ℕ) (v i : ℕ) (h : ∀ l < i, d₁ l = d₂ l) :
    famKey d₁ v i = famKey d₂ v i := by
  unfold famKey
  exact Finset.sum_congr rfl (fun l hl => by rw [h l (Finset.mem_range.mp hl)])

theorem fam_key_idx_lt (kk : ℕ) (d : ℕ → ℕ) (v : ℕ) : sC kk - 1 + famKey d v (sC kk - 1) < nDig kk := by
  have := fam_key_lt d v (sC kk - 1); unfold nDig; omega

theorem fam_colorOf_congr (kk : ℕ) (d₁ d₂ : ℕ → ℕ) (h : ∀ i < nDig kk, d₁ i = d₂ i) (v : ℕ) :
    colorOf kk d₁ v = colorOf kk d₂ v := by
  rw [fam_colorOf_eq, fam_colorOf_eq, fam_key_congr d₁ d₂ v _ (fun l hl => h l (by
    have := fam_key_idx_lt kk d₂ v; omega))]
  exact h _ (fam_key_idx_lt kk d₂ v)

/-- The inner bit loop of the leaf of `enum`. -/
def famInner (kk : ℕ) : Stmt :=
  forL 6 (C 0) (C (sC kk - 1)) (
    .set 5 (V 5 +' rdE 10 (V 4 *' V 9 +' rdE 15 (V 6)) *' V 7) ;;
    .set 7 (V 7 *' C 2))

theorem fam_pow_le (c : Ctx) {i : ℕ} (hi : i ≤ sC c.kk - 1) : ((2 : ℤ) ^ i) ≤ c.B := by
  have h1 : (2 : ℕ) ^ i ≤ 2 ^ (sC c.kk - 1) := Nat.pow_le_pow_right (by norm_num) hi
  have h2 := c.hKC
  simp only [KC] at h2
  have : ((2 ^ i : ℕ) : ℤ) ≤ ((2 ^ (sC c.kk - 1) : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at this h2
  omega

theorem fam_nDig_le (c : Ctx) : ((nDig c.kk : ℕ) : ℤ) ≤ c.B := by
  have h2 := c.hKC
  simp only [KC] at h2
  push_cast at h2 ⊢
  have : (0:ℤ) ≤ 2 ^ (sC c.kk - 1) := by positivity
  omega

theorem fam_sC_le (c : Ctx) : ((sC c.kk : ℕ) : ℤ) ≤ c.B := by
  have h2 := c.hKC
  simp only [KC, sC] at h2 ⊢
  push_cast at h2 ⊢
  have : (0:ℤ) ≤ 2 ^ (2 * c.kk - 1 - 1) := by positivity
  have : (0:ℤ) ≤ ((nDig c.kk : ℕ) : ℤ) := by positivity
  omega

theorem fam_inner_ok (c : Ctx) {P : Program} {dd : ℕ} (d : ℕ → ℕ) (v : ℕ) (hv : v < c.n)
    (σ : State) (h4 : σ.loc 4 = v) (h9 : σ.loc 9 = M.Lof c.n) (h5 : σ.loc 5 = 0) (h7 : σ.loc 7 = 1)
    (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem) (hbits : BitsOK c.n σ.mem (M.Lof c.n))
    (hdig : ∀ i < sC c.kk - 1, ar c.n σ.mem 15 i = d i) (hd : ∀ i < sC c.kk - 1, d i < M.Lof c.n) :
    Ends c.lim P dd (famInner c.kk) σ (100 * sC c.kk)
      (fun σ' => σ'.mem = σ.mem ∧ σ'.loc 5 = famKey d v (sC c.kk - 1) ∧
        (∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → σ'.loc x = σ.loc x) ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B)) := by
  have hB0 := c.B_nonneg
  let I : ℕ → State → Prop := fun i σ' =>
    σ'.loc 6 = i ∧ σ'.mem = σ.mem ∧ σ'.loc 5 = famKey d v i ∧ σ'.loc 7 = 2 ^ i ∧
      (∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → σ'.loc x = σ.loc x) ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B)
  have hPB0 : PB c.B σ := ⟨hloc, hst.1⟩
  unfold famInner
  refine Ends.forL' 0 (sC c.kk - 1) (Nat.zero_le _) I (fun _ => 40)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, rfl, by simp [h5, famKey], by simp [h7], fun x h5' h6' h7' => by
      simp [Function.update_apply, h6'], locs_update hloc 6 le_rfl hB0⟩
  · intro j σ' _ _ hI
    refine ⟨hI.1, Expr.safe ⟨hI.2.2.2.2.2, hI.2.1 ▸ hst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [C]⟩
  · intro j σ' _ hj _
    have h1 := fam_sC_le c
    have h2 : ((j + 1 : ℕ) : ℤ) ≤ ((sC c.kk : ℕ) : ℤ) := by exact_mod_cast (show j + 1 ≤ sC c.kk by omega)
    exact c.small_word (by push_cast at h2; omega)
  · intro j σ' _ hj hI
    obtain ⟨h6, hm, hk, hp, hfr, hl⟩ := hI
    have hst' : Std c σ'.mem := hm ▸ hst
    have hPB : PB c.B σ' := ⟨hl, hst'.1⟩
    have h4' : σ'.loc 4 = v := by rw [hfr 4 (by omega) (by omega) (by omega), h4]
    have h9' : σ'.loc 9 = M.Lof c.n := by rw [hfr 9 (by omega) (by omega) (by omega), h9]
    have e1 : (rdE 15 (V 6)).val σ' = d j := by
      rw [val_rdE hst'.2 15 (V 6) j (by simp [h6]), arr_eq_ar, hm, hdig j hj]
    have e2 : (rdE 10 (V 4 *' V 9 +' rdE 15 (V 6))).val σ' =
        if Nat.testBit v (d j) then 1 else 0 := by
      rw [val_rdE hst'.2 10 _ (v * M.Lof c.n + d j) (by simp [e1, h4', h9']), arr_eq_ar, hm,
        hbits v hv (d j) (hd j hj)]
    have hkey := fam_key_lt d v (j + 1)
    have hkB := fam_pow_le c (i := j + 1) (by omega)
    have hkey' : ((famKey d v (j + 1) : ℕ) : ℤ) ≤ c.B := by
      have : ((famKey d v (j + 1) : ℕ) : ℤ) < ((2 ^ (j + 1) : ℕ) : ℤ) := by exact_mod_cast hkey
      push_cast at this; omega
    have e3 : (V 5 +' rdE 10 (V 4 *' V 9 +' rdE 15 (V 6)) *' V 7).val σ' = famKey d v (j + 1) := by
      simp only [Expr.val, Op.eval]
      rw [e2, fam_key_succ]
      simp only [V, Expr.val] at *
      rw [hk, hp]; split_ifs <;> push_cast <;> ring
    refine Ends.seq' 36 4 (Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
    rw [e3]
    have hl2 := locs_update hl 5 (by positivity) hkey'
    have hPB2 : PB c.B { σ' with loc := Function.update σ'.loc 5 (famKey d v (j + 1) : ℤ) } := ⟨hl2, hst'.1⟩
    refine Ends.set' (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    have hval7 : (V 7 *' C 2).val { σ' with loc := Function.update σ'.loc 5 (famKey d v (j + 1) : ℤ) } =
        2 ^ (j + 1) := by
      simp only [Expr.val, Op.eval, V, C, Function.update_apply]; simp [hp]; ring
    rw [hval7]
    have hp2 := fam_pow_le c (i := j + 1) (by omega)
    have hl3 := locs_update hl2 7 (by positivity) hp2
    have h1 := fam_sC_le c
    have h2 : ((j + 1 : ℕ) : ℤ) ≤ ((sC c.kk : ℕ) : ℤ) := by exact_mod_cast (show j + 1 ≤ sC c.kk by omega)
    have hl4 := locs_update hl3 6 (v := (j : ℤ) + 1) (by positivity) (by push_cast at h2; omega)
    refine ⟨by simp [h6], by simp, hm, by simp, by simp, fun x h5' h6' h7' => ?_, hl4⟩
    simp [Function.update_apply, h5', h6', h7', hfr x h5' h6' h7']
  · intro σ' hI
    exact ⟨hI.2.1, hI.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost, Nat.sub_zero]
    have := c.hk; unfold sC; omega

/-! ## The specification pieces of `enum` -/

section specs
open M
variable (c : Ctx)

def famPre (j : ℕ) (d : ℕ → ℕ) (m : ℕ → ℤ) : Prop :=
  j ≤ nDig c.kk ∧ ar c.n m 13 0 = Lof c.n ∧ BitsOK c.n m (Lof c.n) ∧
    (∀ i < j, d i < base c.kk (Lof c.n) i) ∧ (∀ i < j, ar c.n m 15 i = d i) ∧ 0 ≤ ar c.n m 13 6 ∧
    (ar c.n m 13 6).toNat + blk c.kk (Lof c.n) j ≤ NFof c.kk c.n

def famPost (j : ℕ) (d : ℕ → ℕ) (m m' : ℕ → ℤ) (_ : ℤ) : Prop :=
  Same c.n [11, 13, 15] m m' ∧
    ar c.n m' 13 6 = ar c.n m 13 6 + blk c.kk (Lof c.n) j ∧ (∀ i, i ≠ 6 → ar c.n m' 13 i = ar c.n m 13 i) ∧
    (∀ i < j, ar c.n m' 15 i = ar c.n m 15 i) ∧
    (∀ t < blk c.kk (Lof c.n) j, ∀ v < c.n,
      ar c.n m' 11 (((ar c.n m 13 6).toNat + t) * c.n + v) = colorOf c.kk (extend c.kk (Lof c.n) d j t) v) ∧
    (∀ idx, (idx < (ar c.n m 13 6).toNat * c.n ∨ ((ar c.n m 13 6).toNat + blk c.kk (Lof c.n) j) * c.n ≤ idx) →
      ar c.n m' 11 idx = ar c.n m 11 idx)

def famT (j : ℕ) : ℕ := K * (c.n + 1) * (sC c.kk + 2) * (nDig c.kk + 1 - j) * blk1 c.kk (Lof c.n) j + K

theorem fam_S_enum_eq (j : ℕ) (d : ℕ → ℕ) :
    S_enum c j d = SpecP c (nDig c.kk + 1 - j) (enumB c.kk) [j] (famPre c j d) (fun _ => famT c j)
      (famPost c j d) := rfl

theorem fam_NF_bound : ((NFof c.kk c.n : ℕ) : ℤ) * (c.n + 1) + 1000 ≤ c.B := by
  have := c.hNF; simp only [NFof, Lof]; push_cast; exact this

end specs

theorem fam_same_ar {n : ℕ} {rs : List ℕ} {m m' : ℕ → ℤ} (h : Same n rs m m') {r : ℕ} (hr : r < 20)
    (hn : r ∉ rs) (i : ℕ) : ar n m' r i = ar n m r i :=
  h.2 r hr hn i

/-! ## Shape of `enum` -/

def famBodyV (kk : ℕ) : Stmt :=
  .set 5 (C 0) ;; .set 7 (C 1) ;; famInner kk ;;
  wr 11 (V 8 *' nE +' V 4) (rdE 15 (C (sC kk - 1) +' V 5))

def famLeaf (kk : ℕ) : Stmt :=
  .set 8 (rdE 13 (C 6)) ;; .set 9 (rdE 13 (C 0)) ;; forL 4 (C 0) nE (famBodyV kk) ;;
  wr 13 (C 6) (V 8 +' C 1)

def famNode (kk : ℕ) (callS : Stmt) : Stmt :=
  .set 9 (rdE 13 (C 0)) ;;
  .ite (V 1 <' C (sC kk - 1)) (.set 3 (V 9)) (.set 3 (C (sC kk))) ;;
  forL 2 (C 0) (V 3) (wr 15 (V 1) (V 2) ;; callS)

theorem fam_enumB_eq (kk : ℕ) :
    enumB kk = .ite (V 1 =' C (nDig kk)) (famLeaf kk) (famNode kk (.call pEnum [C 0, V 1 +' C 1] 0)) := rfl

/-! ## The leaf: one row of the color table -/

/-- Invariant of the vertex loop of the leaf. -/
def famJ (c : Ctx) (d : ℕ → ℕ) (m : ℕ → ℤ) (σs : State) (ci : ℕ) (v : ℕ) (σ' : State) : Prop :=
  σ'.loc 4 = v ∧ (∀ x, x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → σ'.loc x = σs.loc x) ∧
    (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ Std c σ'.mem ∧ Same c.n [11] m σ'.mem ∧
    (∀ w < v, ar c.n σ'.mem 11 (ci * c.n + w) = colorOf c.kk d w) ∧
    (∀ idx, (idx < ci * c.n ∨ ci * c.n + v ≤ idx) → ar c.n σ'.mem 11 idx = ar c.n m 11 idx)

theorem fam_bodyV_ok (c : Ctx) {P : Program} {dd : ℕ} (d : ℕ → ℕ) (m : ℕ → ℤ) (σs : State) (ci : ℕ)
    (hpre : famPre c (nDig c.kk) d m) (hci : ci < M.NFof c.kk c.n)
    (h8 : σs.loc 8 = ci) (h9 : σs.loc 9 = M.Lof c.n)
    (v : ℕ) (hv : v < c.n) (σ' : State) (hJ : famJ c d m σs ci v σ') :
    Ends c.lim P dd (famBodyV c.kk) σ' (100 * sC c.kk + 40)
      (fun σ'' => σ''.loc 4 = v ∧
        famJ c d m σs ci (v + 1) { σ'' with loc := Function.update σ''.loc 4 ((v : ℤ) + 1) }) := by
  have hB0 := c.B_nonneg
  have hB100 := c.B_ge
  obtain ⟨hpj, hp0, hpbits, hpd, hpdig, hp6, hpNF⟩ := hpre
  obtain ⟨h4, hfr, hl, hst, hsame, hrows, hother⟩ := hJ
  have hPB : PB c.B σ' := ⟨hl, hst.1⟩
  unfold famBodyV
  refine Ends.seq' 2 (100 * sC c.kk + 38) (Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_)
    (by omega)
  have hl1 := locs_update hl 5 (v := ((C 0).val σ')) (by simp) (by simp [hB0])
  refine Ends.seq' 2 (100 * sC c.kk + 36)
    (Ends.set' (Expr.safe (σ := { σ' with loc := Function.update σ'.loc 5 ((C 0).val σ') })
      ⟨hl1, hst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  simp only [val_C, Nat.cast_zero, Nat.cast_one]
  have hl2 : ∀ x, 0 ≤ Function.update (Function.update σ'.loc 5 0) 7 1 x ∧
      Function.update (Function.update σ'.loc 5 0) 7 1 x ≤ c.B :=
    locs_update (by simpa using hl1) 7 (by simp) (by omega)
  set σ1 : State := ⟨Function.update (Function.update σ'.loc 5 0) 7 1, σ'.mem⟩ with hσ1
  have hbits1 : BitsOK c.n σ1.mem (M.Lof c.n) := by
    intro w hw b hb; rw [show σ1.mem = σ'.mem from rfl, fam_same_ar hsame (by norm_num) (by simp)]
    exact hpbits w hw b hb
  have hdig1 : ∀ i < sC c.kk - 1, ar c.n σ1.mem 15 i = d i := by
    intro i hi; rw [show σ1.mem = σ'.mem from rfl, fam_same_ar hsame (by norm_num) (by simp)]
    exact hpdig i (by have := fam_key_idx_lt c.kk d 0; omega)
  have hd1 : ∀ i < sC c.kk - 1, d i < M.Lof c.n := by
    intro i hi
    have := hpd i (by have := fam_key_idx_lt c.kk d 0; omega)
    simpa [base, hi] using this
  refine Ends.seq' (100 * sC c.kk) 36 (Ends.mono'
    (fam_inner_ok c d v hv σ1 (by simp [σ1, Function.update_apply, h4]) (by
      simp [σ1, Function.update_apply, hfr 9 (by omega) (by omega) (by omega) (by omega), h9])
      (by simp [σ1]) (by simp [σ1]) hl2 hst hbits1 hdig1 hd1) le_rfl ?_) (by omega)
  rintro σ2 ⟨hm2, hk2, hfr2, hl3⟩
  have hm2' : σ2.mem = σ'.mem := hm2
  have hst2 : Std c σ2.mem := hm2' ▸ hst
  have hPB2 : PB c.B σ2 := ⟨hl3, hst2.1⟩
  have h42 : σ2.loc 4 = v := by rw [hfr2 4 (by omega) (by omega) (by omega)]; simp [σ1, h4]
  have h82 : σ2.loc 8 = ci := by
    rw [hfr2 8 (by omega) (by omega) (by omega)]
    simp [σ1, hfr 8 (by omega) (by omega) (by omega) (by omega), h8]
  have hidx : ci * c.n + v < M.NFof c.kk c.n * c.n := by
    have : (ci + 1) * c.n ≤ M.NFof c.kk c.n * c.n := Nat.mul_le_mul_right _ hci
    nlinarith
  have hNFb := fam_NF_bound c
  have hidxB : ((ci * c.n + v : ℕ) : ℤ) ≤ c.B := by
    have : ((ci * c.n + v : ℕ) : ℤ) < ((M.NFof c.kk c.n * c.n : ℕ) : ℤ) := by exact_mod_cast hidx
    push_cast at this ⊢; nlinarith
  have haddr : (A 11 (V 8 *' nE +' V 4)).val σ2 = (cell c.n 11 (ci * c.n + v) : ℤ) :=
    val_A_nat hst2.2 11 _ _ (by simp [V, h82, h42, hst2.2])
  have hki := fam_key_idx_lt c.kk d v
  have hval : (rdE 15 (C (sC c.kk - 1) +' V 5)).val σ2 = colorOf c.kk d v := by
    rw [val_rdE hst2.2 15 _ (sC c.kk - 1 + famKey d v (sC c.kk - 1)) (by simp [V, hk2]), arr_eq_ar, hm2',
      fam_same_ar hsame (by norm_num) (by simp), hpdig _ hki, fam_colorOf_eq]
  have hcol0 : (0 : ℤ) ≤ colorOf c.kk d v ∧ (colorOf c.kk d v : ℤ) ≤ c.B := by
    rw [← hval, val_rdE hst2.2 15 _ (sC c.kk - 1 + famKey d v (sC c.kk - 1)) (by simp [V, hk2])]
    exact hst2.1 _
  unfold wr
  refine Ends.store' (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (by rw [haddr]; exact c.addr (by norm_num) hidxB) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  rw [haddr, hval]
  simp only [Int.toNat_natCast]
  refine ⟨h42, by simp, fun x h4' h5' h6' h7' => ?_, ?_, ?_, ?_, fun w hw => ?_, fun idx hidx' => ?_⟩
  · simp only [Function.update_apply, if_neg h4']
    rw [hfr2 x h5' h6' h7']
    simp [σ1, h5', h7', hfr x h4' h5' h6' h7']
  · have := c.n_le
    exact locs_update hl3 4 (by positivity) (by push_cast; omega)
  · exact Std.store hst2 hcol0.1 hcol0.2
  · rw [hm2']; exact hsame.trans (Same.store (by simp) (by norm_num) _ _)
  · by_cases hwv : w = v
    · subst hwv; exact ar_update_same _ _
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), hm2']
      exact hrows w (by omega)
  · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), hm2']
    exact hother idx (by omega)

theorem fam_leaf_ok (c : Ctx) {P : Program} {dd : ℕ} (d : ℕ → ℕ) (σ : State)
    (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem) (hpre : famPre c (nDig c.kk) d σ.mem) :
    Ends c.lim P dd (famLeaf c.kk) σ (c.n * (100 * sC c.kk + 60) + 80)
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧
        famPost c (nDig c.kk) d σ.mem σ'.mem (σ'.loc 0)) := by
  have hB0 := c.B_nonneg
  have hB100 := c.B_ge
  have hpre' := hpre
  obtain ⟨hpj, hp0, hpbits, hpd, hpdig, hp6, hpNF⟩ := hpre'
  rw [fam_blk_ge c.kk _ _ le_rfl] at hpNF
  set m := σ.mem with hm
  set ci := (ar c.n m 13 6).toNat with hci_def
  have hci : (ci : ℤ) = ar c.n m 13 6 := Int.toNat_of_nonneg hp6
  have hciNF : ci < M.NFof c.kk c.n := by omega
  have hNFb := fam_NF_bound c
  have hciB : (ci : ℤ) + 1 ≤ c.B := by
    have : ((ci + 1 : ℕ) : ℤ) ≤ ((M.NFof c.kk c.n : ℕ) : ℤ) := by exact_mod_cast hciNF
    push_cast at this; nlinarith
  have hLB : (M.Lof c.n : ℤ) ≤ c.B := by rw [← hp0]; exact (hst.1 _).2
  have hPB : PB c.B σ := ⟨hloc, hst.1⟩
  have e8 : (rdE 13 (C 6)).val σ = ci := by
    rw [val_rdE hst.2 13 _ 6 (by simp), arr_eq_ar, hci]
  unfold famLeaf
  refine Ends.seq' 15 (c.n * (100 * sC c.kk + 60) + 65)
    (Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  rw [e8]
  have hl1 := locs_update hloc 8 (v := (ci : ℤ)) (by positivity) (by omega)
  have hPB1 : PB c.B ⟨Function.update σ.loc 8 (ci : ℤ), m⟩ := ⟨hl1, hst.1⟩
  have e9 : (rdE 13 (C 0)).val (⟨Function.update σ.loc 8 (ci : ℤ), m⟩ : State) = M.Lof c.n := by
    rw [val_rdE (σ := (⟨Function.update σ.loc 8 (ci : ℤ), m⟩ : State)) hst.2 13 _ 0 (by simp), arr_eq_ar, hp0]
  refine Ends.seq' 15 (c.n * (100 * sC c.kk + 60) + 50)
    (Ends.set' (Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  rw [e9]
  set σs : State := ⟨Function.update (Function.update σ.loc 8 (ci : ℤ)) 9 (M.Lof c.n : ℤ), m⟩ with hσs
  have hls : ∀ x, 0 ≤ σs.loc x ∧ σs.loc x ≤ c.B := locs_update hl1 9 (by positivity) hLB
  have hPBs : PB c.B σs := ⟨hls, hst.1⟩
  have hs8 : σs.loc 8 = ci := by simp [σs]
  have hs9 : σs.loc 9 = M.Lof c.n := by simp [σs]
  refine Ends.seq' (c.n * (100 * sC c.kk + 60) + 30) 20 ?_ (by omega)
  refine Ends.forL' 0 c.n (Nat.zero_le _) (famJ c d m σs ci) (fun _ => 100 * sC c.kk + 40)
    (Expr.safe hPBs c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, fun x h4 _ _ _ => by simp [Function.update_apply, h4], locs_update hls 4 le_rfl hB0,
      hst, Same.refl _ _ _, fun w hw => absurd hw (Nat.not_lt_zero _), fun idx _ => rfl⟩
  · intro j σ' _ _ hJ
    exact ⟨hJ.1, Expr.safe ⟨hJ.2.2.1, hJ.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hJ.2.2.2.1.2]⟩
  · intro j σ' _ hj _
    have := c.n_le
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hJ
    exact fam_bodyV_ok c d m σs ci hpre hciNF hs8 hs9 j hj σ' hJ
  · intro σ' hJ
    obtain ⟨h4, hfr, hl, hst', hsame, hrows, hother⟩ := hJ
    have hPB' : PB c.B σ' := ⟨hl, hst'.1⟩
    have h8' : σ'.loc 8 = ci := by rw [hfr 8 (by omega) (by omega) (by omega) (by omega), hs8]
    have haddr : (A 13 (C 6)).val σ' = (cell c.n 13 6 : ℤ) := val_A_nat hst'.2 13 _ 6 (by simp)
    have hval : (V 8 +' C 1).val σ' = (ci : ℤ) + 1 := by simp [V, C, h8']
    unfold wr
    refine Ends.store' (Expr.safe hPB' c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB' c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
      (by rw [haddr]; exact c.addr (by norm_num) (by push_cast; omega)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    rw [haddr, hval]
    simp only [Int.toNat_natCast]
    have h0' : σ'.loc 0 = σ.loc 0 := by
      rw [hfr 0 (by omega) (by omega) (by omega) (by omega)]; simp [σs]
    refine ⟨Std.store hst' (by positivity) hciB, by rw [h0']; exact (hloc 0).1, by rw [h0']; exact (hloc 0).2,
      ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun t ht v hv => ?_, fun idx hidx => ?_⟩
    · exact (hsame.mono (by simp)).trans (Same.store (by simp) (by norm_num) _ _)
    · rw [ar_update_same, fam_blk_ge c.kk _ _ le_rfl, ← hci]; push_cast; ring
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hi), fam_same_ar hsame (by norm_num) (by simp)]
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)),
        fam_same_ar hsame (by norm_num) (by simp)]
    · rw [fam_blk_ge c.kk _ _ le_rfl] at ht
      obtain rfl : t = 0 := by omega
      rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)), ← hci_def, Nat.add_zero,
        hrows v hv]
      congr 1
      exact fam_colorOf_congr c.kk d _ (fun i hi => by simp [extend, hi]) v
    · rw [fam_blk_ge c.kk _ _ le_rfl, ← hci_def] at hidx
      rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)), hother idx (by
        rcases hidx with h | h
        · exact Or.inl h
        · right; nlinarith)]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost, Nat.sub_zero]
    nlinarith

/-! ## Internal nodes: the digit loop -/

theorem fam_base_le (c : Ctx) (j : ℕ) : ((base c.kk (M.Lof c.n) j : ℕ) : ℤ) ≤ c.B ∧
    (M.Lof c.n : ℤ) ≤ c.B := by
  have hL : (M.Lof c.n : ℤ) ≤ c.B := by
    have h1 : M.Lof c.n ≤ c.n := by
      unfold M.Lof
      rcases Nat.lt_or_ge c.n 2 with h | h
      · rw [Nat.clog_of_right_le_one (by omega)]; omega
      · exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
    have := c.n_le
    have : ((M.Lof c.n : ℕ) : ℤ) ≤ c.n := by exact_mod_cast h1
    omega
  refine ⟨?_, hL⟩
  unfold base
  split_ifs
  · exact hL
  · exact fam_sC_le c

/-- Invariant of the digit loop. -/
def famI (c : Ctx) (j : ℕ) (d : ℕ → ℕ) (m : ℕ → ℤ) (e : ℕ) (σ' : State) : Prop :=
  σ'.loc 2 = e ∧ σ'.loc 1 = j ∧ σ'.loc 3 = base c.kk (M.Lof c.n) j ∧
    (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ Std c σ'.mem ∧ Same c.n [11, 13, 15] m σ'.mem ∧
    ar c.n σ'.mem 13 6 = ar c.n m 13 6 + ((e * blk c.kk (M.Lof c.n) (j + 1) : ℕ) : ℤ) ∧
    (∀ i, i ≠ 6 → ar c.n σ'.mem 13 i = ar c.n m 13 i) ∧
    (∀ i < j, ar c.n σ'.mem 15 i = ar c.n m 15 i) ∧
    (∀ t < e * blk c.kk (M.Lof c.n) (j + 1), ∀ v < c.n,
      ar c.n σ'.mem 11 (((ar c.n m 13 6).toNat + t) * c.n + v) =
        colorOf c.kk (extend c.kk (M.Lof c.n) d j t) v) ∧
    (∀ idx, (idx < (ar c.n m 13 6).toNat * c.n ∨
        ((ar c.n m 13 6).toNat + e * blk c.kk (M.Lof c.n) (j + 1)) * c.n ≤ idx) →
      ar c.n σ'.mem 11 idx = ar c.n m 11 idx)

theorem fam_digit_ok (c : Ctx) (j : ℕ) (hj : j < nDig c.kk) (ih : ∀ d, S_enum c (j + 1) d)
    (d : ℕ → ℕ) (m : ℕ → ℤ) (hpre : famPre c j d m) (dd : ℕ) (hdd : dd + (nDig c.kk + 1 - j) ≤ c.lim.depth)
    (e : ℕ) (he : e < base c.kk (M.Lof c.n) j) (σ' : State) (hI : famI c j d m e σ') :
    Ends c.lim (prog c.kk) dd (wr 15 (V 1) (V 2) ;; .call pEnum [C 0, V 1 +' C 1] 0) σ'
      (famT c (j + 1) + 21)
      (fun σ'' => σ''.loc 2 = e ∧
        famI c j d m (e + 1) { σ'' with loc := Function.update σ''.loc 2 ((e : ℤ) + 1) }) := by
  have hB0 := c.B_nonneg
  obtain ⟨hpj, hp0, hpbits, hpd, hpdig, hp6, hpNF⟩ := hpre
  obtain ⟨h2, h1, h3, hl, hst, hsame, h6, h13, h15, hrows, hother⟩ := hI
  set bl := blk c.kk (M.Lof c.n) (j + 1) with hbl
  set ci := (ar c.n m 13 6).toNat with hci_def
  have hci : (ci : ℤ) = ar c.n m 13 6 := Int.toNat_of_nonneg hp6
  have hblk := fam_blk_succ c.kk (M.Lof c.n) j hj
  have heb : (e + 1) * bl ≤ blk c.kk (M.Lof c.n) j := by
    rw [hblk]; exact Nat.mul_le_mul_right _ he
  have hPB : PB c.B σ' := ⟨hl, hst.1⟩
  have hjB : (j : ℤ) ≤ c.B := by
    have := fam_nDig_le c; have : (j : ℤ) ≤ (nDig c.kk : ℕ) := by exact_mod_cast hj.le
    omega
  have heB : (e : ℤ) + 1 ≤ c.B := by
    have := (fam_base_le c j).1
    have : ((e + 1 : ℕ) : ℤ) ≤ ((base c.kk (M.Lof c.n) j : ℕ) : ℤ) := by exact_mod_cast he
    push_cast at this; omega
  have haddr : (A 15 (V 1)).val σ' = (cell c.n 15 j : ℤ) := val_A_nat hst.2 15 _ j (by simp [V, h1])
  have hval : (V 2).val σ' = (e : ℤ) := by simp [V, h2]
  have he0 : (0 : ℤ) ≤ (V 2).val σ' := by rw [hval]; positivity
  have heB' : (V 2).val σ' ≤ c.B := by rw [hval]; omega
  unfold wr
  refine Ends.seq' 15 (famT c (j + 1) + 6) (Ends.store' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (Expr.safe hPB c.hl _ rfl trivial) (by rw [haddr]; exact c.addr (by norm_num) hjB) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_)
    (by omega)
  rw [haddr, hval]
  simp only [Int.toNat_natCast]
  set m1 := Function.update σ'.mem (cell c.n 15 j) (e : ℤ) with hm1
  have hst1 : Std c m1 := Std.store hst (by positivity) (by omega)
  have hl' : ∀ x, 0 ≤ (⟨σ'.loc, m1⟩ : State).loc x ∧ (⟨σ'.loc, m1⟩ : State).loc x ≤ c.B := hl
  have hPB1 : PB c.B ⟨σ'.loc, m1⟩ := ⟨hl, hst1.1⟩
  have e13 : ∀ i, ar c.n m1 13 i = ar c.n σ'.mem 13 i := fun i =>
    ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))
  have e11 : ∀ i, ar c.n m1 11 i = ar c.n σ'.mem 11 i := fun i =>
    ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))
  have e10 : ∀ i, ar c.n m1 10 i = ar c.n m 10 i := fun i => by
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)),
      fam_same_ar hsame (by norm_num) (by simp)]
  have h6' : ar c.n m1 13 6 = ar c.n m 13 6 + ((e * bl : ℕ) : ℤ) := by rw [e13, h6]
  have hci1 : (ar c.n m1 13 6).toNat = ci + e * bl := by
    rw [h6', ← hci]; push_cast; omega
  have hpre1 : famPre c (j + 1) (Function.update d j e) m1 := by
    refine ⟨by omega, by rw [e13, h13 0 (by norm_num), hp0], fun v hv b hb => by rw [e10]; exact hpbits v hv b hb,
      fun i hi => ?_, fun i hi => ?_, by rw [h6']; positivity, ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [he]
      · rw [Function.update_of_ne hij]; exact hpd i (by omega)
    · by_cases hij : i = j
      · subst hij; rw [hm1, ar_update_same]; simp
      · rw [hm1, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hij), h15 i (by omega),
          hpdig i (by omega), Function.update_of_ne hij]
    · rw [hci1]
      have : ci + blk c.kk (M.Lof c.n) j ≤ M.NFof c.kk c.n := hpNF
      nlinarith
  have hS := ih (Function.update d j e)
  rw [fam_S_enum_eq] at hS
  refine SpecP.call hS (prog_get c.kk).2.2.2.2.1 (by omega) (by omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (by simp [V, C, h1]) (by
      intro a ha; simp only [List.mem_singleton] at ha; subst ha
      have := fam_nDig_le c
      have : ((j + 1 : ℕ) : ℤ) ≤ (nDig c.kk : ℕ) := by exact_mod_cast hj
      constructor <;> omega) hst1 hpre1 ?_ (by simp [V, C, Expr.cost]; omega)
  intro m' r hst' hr0 hrB hpost
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hpost
  have hl2 := locs_update (locs_update hl 0 hr0 hrB) 2 (v := (e : ℤ) + 1) (by positivity) heB
  refine ⟨by simp [Function.update_apply, h2], by simp, by simp [Function.update_apply, h1],
    by simp [Function.update_apply, h3], hl2, hst', ?_, ?_, fun i hi => ?_, fun i hi => ?_,
    fun t ht v hv => ?_, fun idx hidx => ?_⟩
  · exact (hsame.trans (Same.store (by simp) (by norm_num) _ _)).trans q1
  · rw [q2, h6']; push_cast; ring
  · rw [q3 i hi, e13, h13 i hi]
  · rw [q4 i (by omega), hm1, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega)), h15 i hi]
  · by_cases ht' : t < e * bl
    · rw [q6 _ (Or.inl (by rw [hci1]; nlinarith)), e11, hrows t ht' v hv]
    · obtain ⟨t', rfl⟩ : ∃ t', t = e * bl + t' := ⟨t - e * bl, by omega⟩
      have ht2 : e * bl + t' < (e + 1) * bl := ht
      have ht'' : t' < bl := by
        have : (e + 1) * bl = e * bl + bl := by ring
        omega
      have := q5 t' ht'' v hv
      rw [hci1, show ci + e * bl + t' = ci + (e * bl + t') by ring] at this
      rw [this]
      congr 1
      exact (fam_colorOf_congr c.kk _ _ (fam_extend_split c.kk (M.Lof c.n) d j e t' hj he ht'') v).symm
  · have hidx' : idx < ci * c.n ∨ (ci + (e + 1) * bl) * c.n ≤ idx := hidx
    have hq : (ci + (e + 1) * bl) * c.n = (ci + e * bl + bl) * c.n := by ring
    rw [q6 idx (by
      rw [hci1]
      rcases hidx' with h | h
      · left; exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega))
      · right; rw [← hq]; exact h), e11]
    exact hother idx (by
      rcases hidx' with h | h
      · left; exact h
      · right
        have h3 : ci + e * bl ≤ ci + (e + 1) * bl := by
          have : (e + 1) * bl = e * bl + bl := by ring
          omega
        exact le_trans (Nat.mul_le_mul_right _ h3) h)

theorem fam_loop_ok (c : Ctx) (j : ℕ) (hj : j < nDig c.kk) (ih : ∀ d, S_enum c (j + 1) d)
    (d : ℕ → ℕ) (dd : ℕ) (hdd : dd + (nDig c.kk + 1 - j) ≤ c.lim.depth) (σ : State)
    (h1 : σ.loc 1 = j) (h3 : σ.loc 3 = base c.kk (M.Lof c.n) j)
    (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem) (hpre : famPre c j d σ.mem) :
    Ends c.lim (prog c.kk) dd (forL 2 (C 0) (V 3) (wr 15 (V 1) (V 2) ;; .call pEnum [C 0, V 1 +' C 1] 0)) σ
      (6 + base c.kk (M.Lof c.n) j * (famT c (j + 1) + 29))
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧
        famPost c j d σ.mem σ'.mem (σ'.loc 0)) := by
  have hB0 := c.B_nonneg
  have hpre' := hpre
  obtain ⟨hpj, hp0, hpbits, hpd, hpdig, hp6, hpNF⟩ := hpre'
  have hblk := fam_blk_succ c.kk (M.Lof c.n) j hj
  have hbB := (fam_base_le c j).1
  refine Ends.forL' 0 (base c.kk (M.Lof c.n) j) (Nat.zero_le _) (famI c j d σ.mem)
    (fun _ => famT c (j + 1) + 21) (Expr.safe ⟨hloc, hst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [h1], by simp [h3], locs_update hloc 2 le_rfl hB0, hst, Same.refl _ _ _,
      by simp, fun i _ => rfl, fun i _ => rfl, fun t ht => by simp at ht, fun idx _ => rfl⟩
  · intro e σ' _ _ hI
    exact ⟨hI.1, trivial, by simp [V, hI.2.2.1]⟩
  · intro e σ' _ he _
    have : ((e + 1 : ℕ) : ℤ) ≤ ((base c.kk (M.Lof c.n) j : ℕ) : ℤ) := by exact_mod_cast he
    exact c.small_word (by push_cast at this; omega)
  · intro e σ' _ he hI
    exact fam_digit_ok c j hj ih d σ.mem hpre dd hdd e he σ' hI
  · intro σ' hI
    obtain ⟨_, _, _, hl, hst', hsame, h6, h13, h15, hrows, hother⟩ := hI
    refine ⟨hst', (hl 0).1, (hl 0).2, hsame, by rw [h6, hblk], h13, h15, fun t ht v hv => ?_, fun idx hidx => ?_⟩
    · exact hrows t (by rw [← hblk]; exact ht) v hv
    · exact hother idx (by rw [← hblk]; exact hidx)
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, V, C, Expr.cost, Nat.sub_zero]
    nlinarith

theorem fam_node_ok (c : Ctx) (j : ℕ) (hj : j < nDig c.kk) (ih : ∀ d, S_enum c (j + 1) d)
    (d : ℕ → ℕ) (dd : ℕ) (hdd : dd + (nDig c.kk + 1 - j) ≤ c.lim.depth) (σ : State)
    (h1 : σ.loc 1 = j) (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem)
    (hpre : famPre c j d σ.mem) :
    Ends c.lim (prog c.kk) dd (famNode c.kk (.call pEnum [C 0, V 1 +' C 1] 0)) σ
      (27 + base c.kk (M.Lof c.n) j * (famT c (j + 1) + 29))
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧
        famPost c j d σ.mem σ'.mem (σ'.loc 0)) := by
  have hB0 := c.B_nonneg
  have hpre' := hpre
  obtain ⟨hpj, hp0, hpbits, hpd, hpdig, hp6, hpNF⟩ := hpre'
  have hLB := (fam_base_le c j).2
  have hsB := fam_sC_le c
  have hPB : PB c.B σ := ⟨hloc, hst.1⟩
  have e9 : (rdE 13 (C 0)).val σ = M.Lof c.n := by
    rw [val_rdE hst.2 13 _ 0 (by simp), arr_eq_ar, hp0]
  unfold famNode
  refine Ends.seq' 15 (12 + base c.kk (M.Lof c.n) j * (famT c (j + 1) + 29))
    (Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  rw [e9]
  have hl1 := locs_update hloc 9 (v := (M.Lof c.n : ℤ)) (by positivity) hLB
  have hPB1 : PB c.B ⟨Function.update σ.loc 9 (M.Lof c.n : ℤ), σ.mem⟩ := ⟨hl1, hst.1⟩
  refine Ends.seq' 6 (6 + base c.kk (M.Lof c.n) j * (famT c (j + 1) + 29)) ?_ (by omega)
  refine Ends.ite' 2 (Cond.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (fun hc => ?_) (fun hc => ?_) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
  · refine Ends.set' trivial (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    have hb : base c.kk (M.Lof c.n) j = M.Lof c.n := by
      simp only [Cond.Holds, V, C, Expr.val, Function.update_apply] at hc
      simp only [show (1 : ℕ) ≠ 9 by norm_num, if_false, h1] at hc
      unfold base; rw [if_pos (by exact_mod_cast hc)]
    refine fam_loop_ok c j hj ih d dd hdd _ (by simp [h1]) (by simp [hb]) ?_ hst hpre
    exact locs_update hl1 3 (by simp) (by simp; exact hLB)
  · refine Ends.set' (Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    have hb : base c.kk (M.Lof c.n) j = sC c.kk := by
      simp only [Cond.Holds, V, C, Expr.val, Function.update_apply] at hc
      simp only [show (1 : ℕ) ≠ 9 by norm_num, if_false, h1] at hc
      unfold base; rw [if_neg (by exact_mod_cast hc)]
    refine fam_loop_ok c j hj ih d dd hdd _ (by simp [h1]) (by simp [hb, C]) ?_ hst hpre
    exact locs_update hl1 3 (by simp [C]) (by simp [C]; exact hsB)

/-! ## Costs -/

theorem fam_cost_leaf (c : Ctx) : 4 + (c.n * (100 * sC c.kk + 60) + 80) ≤ famT c (nDig c.kk) := by
  simp only [famT, Nat.add_sub_cancel_left, fam_blk1_ge c.kk _ _ le_rfl, K]
  have := c.hk
  have hs : 3 ≤ sC c.kk := by unfold sC; omega
  nlinarith

theorem fam_cost_node (c : Ctx) (j : ℕ) (hj : j < nDig c.kk) :
    4 + (27 + base c.kk (M.Lof c.n) j * (famT c (j + 1) + 29)) ≤ famT c j := by
  have hs : 3 ≤ sC c.kk := by have := c.hk; unfold sC; omega
  obtain ⟨a, ha1, ha2⟩ : ∃ a, nDig c.kk + 1 - j = a + 1 ∧ nDig c.kk + 1 - (j + 1) = a := ⟨nDig c.kk - j, by omega, by omega⟩
  have hB1 := fam_blk1_pos c.kk (M.Lof c.n) (j + 1)
  set b := base c.kk (M.Lof c.n) j
  set Y := K * (c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) (j + 1) with hY
  have hY' : K + 29 ≤ Y := by
    have h1 : 1 ≤ (c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) (j + 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h5 : 5 ≤ (c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) (j + 1) := by
      have : (sC c.kk + 2) ≤ (c.n + 1) * (sC c.kk + 2) := Nat.le_mul_of_pos_left _ (by omega)
      have : (c.n + 1) * (sC c.kk + 2) ≤ (c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) (j + 1) :=
        Nat.le_mul_of_pos_right _ hB1
      omega
    rw [hY, show K * (c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) (j + 1) =
      K * ((c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) (j + 1)) by ring]
    simp only [K] at *
    omega
  have e1 : famT c (j + 1) = Y * a + K := by simp only [famT, ha2, hY]; ring
  have e2 : famT c j = Y * (a + 1) * (b + 1) + K := by
    simp only [famT, ha1, hY, fam_blk1_succ c.kk (M.Lof c.n) j hj, b]; ring
  rw [e1, e2]
  have := Nat.mul_le_mul_right b hY'
  have hK : 31 ≤ K := by simp [K]
  nlinarith

/-! ## Main theorems -/

theorem fam_enum_at (c : Ctx) (j : ℕ) (hj : j ≤ nDig c.kk)
    (ih : j < nDig c.kk → ∀ d, S_enum c (j + 1) d) (d : ℕ → ℕ) : S_enum c j d := by
  rw [fam_S_enum_eq]
  intro hargs dd m hdd hstd hpre
  have hB0 := c.B_nonneg
  have hloc : ∀ x, 0 ≤ (⟨frame (0 :: [(j : ℤ)]), m⟩ : State).loc x ∧
      (⟨frame (0 :: [(j : ℤ)]), m⟩ : State).loc x ≤ c.B := by
    refine frame_bnd _ (fun a ha => ?_) hB0
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨le_rfl, hB0⟩
    · exact hargs a ha
  have h1 : (⟨frame (0 :: [(j : ℤ)]), m⟩ : State).loc 1 = j := rfl
  have hPB : PB c.B ⟨frame (0 :: [(j : ℤ)]), m⟩ := ⟨hloc, hstd.1⟩
  rw [fam_enumB_eq]
  rcases Nat.lt_or_ge j (nDig c.kk) with hlt | hge
  · refine Ends.ite' (27 + base c.kk (M.Lof c.n) j * (famT c (j + 1) + 29))
      (Cond.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (fun hc => ?_) (fun _ => ?_)
      (by have := fam_cost_node c j hlt; simp only [Cond.cost, V, C, Expr.cost]; omega)
    · exfalso
      have hc' : ((j : ℕ) : ℤ) = ((nDig c.kk : ℕ) : ℤ) := hc
      have : j = nDig c.kk := by exact_mod_cast hc'
      omega
    · exact fam_node_ok c j hlt (ih hlt) d dd hdd _ h1 hloc hstd hpre
  · obtain rfl : j = nDig c.kk := le_antisymm hj hge
    refine Ends.ite' (c.n * (100 * sC c.kk + 60) + 80)
      (Cond.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (fun _ => ?_) (fun hc => ?_)
      (by have := fam_cost_leaf c; simp only [Cond.cost, V, C, Expr.cost]; omega)
    · exact fam_leaf_ok c d _ hloc hstd hpre
    · exfalso; exact hc (show ((nDig c.kk : ℕ) : ℤ) = ((nDig c.kk : ℕ) : ℤ) from rfl)

theorem enum_ok (c : Ctx) : ∀ j (d : ℕ → ℕ), S_enum c j d := by
  have key : ∀ t j, j + t = nDig c.kk → ∀ d, S_enum c j d := by
    intro t
    induction t with
    | zero => intro j hj d; exact fam_enum_at c j (by omega) (fun h => absurd h (by omega)) d
    | succ t ihT => intro j hj d; exact fam_enum_at c j (by omega) (fun _ => ihT (j + 1) (by omega)) d
  intro j d
  rcases Nat.lt_or_ge (nDig c.kk) j with hgt | hle
  · rw [fam_S_enum_eq]
    intro _ _ _ _ _ hpre
    exact absurd hpre.1 (by omega)
  · exact key (nDig c.kk - j) j (by omega) d

theorem fam_blk_zero_NF (c : Ctx) : blk c.kk (M.Lof c.n) 0 = M.NFof c.kk c.n := by
  rw [fam_blk_zero]; rfl

theorem initFam_ok (c : Ctx) : S_initFam c := by
  intro _ dd m hdd hstd hpre
  obtain ⟨hp0, hpbits, hp1⟩ := hpre
  have hB0 := c.B_nonneg
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [frame_zero, hB0], hstd.1⟩
  unfold initFamB
  have haddr : (A 13 (C 6)).val (⟨frame [0], m⟩ : State) = (cell c.n 13 6 : ℤ) :=
    val_A_nat hstd.2 13 _ 6 (by simp)
  refine Ends.seq' 15 (famT c 0 + 4) (Ends.store' (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by rw [haddr]; exact c.addr (by norm_num) (by have := c.B_ge; norm_num; omega))
    (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) ?_
  · rw [haddr]
    simp only [Int.toNat_natCast, val_C, Nat.cast_zero]
    set m1 := Function.update m (cell c.n 13 6) 0 with hm1
    have hst1 : Std c m1 := Std.store hstd le_rfl hB0
    have hPB1 : PB c.B ⟨frame [0], m1⟩ := ⟨fun x => by simp [frame_zero, hB0], hst1.1⟩
    have e6 : ar c.n m1 13 6 = 0 := ar_update_same _ _
    have hpre1 : famPre c 0 (fun _ => 0) m1 := by
      refine ⟨Nat.zero_le _, by rw [hm1, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by norm_num)), hp0],
        fun v hv b hb => ?_, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
        by rw [e6], by rw [e6, fam_blk_zero_NF]; simp⟩
      rw [hm1, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))]
      exact hpbits v hv b hb
    have hS := enum_ok c 0 (fun _ => 0)
    rw [fam_S_enum_eq] at hS
    refine SpecP.call hS (prog_get c.kk).2.2.2.2.1 (by omega) (by omega)
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
      (by simp [C]) (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; simp [hB0]) hst1 hpre1 ?_
      (by simp [C, Expr.cost]; omega)
    intro m' r hst' hr0 hrB hpost
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hpost
    refine ⟨hst', hr0, hrB, (Same.store (by simp) (by norm_num) _ _).trans q1, fun i hi => ?_,
      fun ci hci v hv => ?_⟩
    · rw [q3 i hi, hm1, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hi)]
    · have := q5 ci (by rw [fam_blk_zero_NF]; exact hci) v hv
      rw [e6] at this
      simpa [famF] using this
  · simp only [famT, Nat.sub_zero]
    have : K * (c.n + 1) * (sC c.kk + 2) * (nDig c.kk + 2) * blk1 c.kk (M.Lof c.n) 0 =
        K * (c.n + 1) * (sC c.kk + 2) * (nDig c.kk + 1) * blk1 c.kk (M.Lof c.n) 0 +
          K * (c.n + 1) * (sC c.kk + 2) * blk1 c.kk (M.Lof c.n) 0 := by ring
    have hK : 19 ≤ K := by simp [K]
    omega

end ECL


