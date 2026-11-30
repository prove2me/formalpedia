-- Prove2me | Definitions.hex_5a.hex_ad.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_C
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:00:30.181196+00:00
-- url     : https://prove2.me/theorems/5aad3d68-0a9d-487a-98a9-30f582441e52
-- title:
--   L28 library C: one bucketing pass over a record list
-- statement:
--   One pass over a list of records stored in the input frame: for each record it computes the key (shifted inner product with the instance), the base-3 code of its prefix, deduplicates by (key, code), appends new keys to a key list, writes the translated partial-match string into the bucket of its key, and records its origin and the bucket count. The file proves the per-record triple.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_2f.hex_46.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_B


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

infixr:60 " ;; " => Block.seq

/-! ## Main registers -/
abbrev rN := 13
abbrev rTAU := 14
abbrev rW := 15
abbrev rNL := 16
abbrev rNR := 17
abbrev rM3 := 18
abbrev rD := 19
abbrev rN2 := 20
abbrev rKS := 21
abbrev rL := 22
abbrev rNK := 23
abbrev rNF := 24
abbrev rI := 25
abbrev rIR := 26
abbrev rKEY := 27
abbrev rSG := 28
abbrev rDI := 29
abbrev rTMP := 30
abbrev rC := 31
abbrev rPOS := 32
abbrev rB0 := 33
abbrev rS := 34
abbrev rBI := 35
abbrev rTMP2 := 38
abbrev rKL := 39
abbrev rTD := 53
abbrev rTC := 54
abbrev rTM := 55
abbrev rTO := 56
abbrev rTCA := 57
abbrev rC6 := 58
abbrev rC7 := 59
abbrev rDEL := 60
abbrev rGL := 61
abbrev rKO := 62
abbrev rZERO := 63

/-! ## Segment A: record base, dot product, key -/

def segA : Block :=
  S1 (pMul rTMP rI rN) ;; S1 (pAdd rBI rB0 rTMP) ;; S1 (pSet rACC 0) ;; S1 (pSet rT 0) ;;
  S1 (pAdd rBASE rBI rZERO) ;; S1 (pSet rBASE2 3) ;; S1 (pAdd rTR rN rZERO) ;; dotLoop ;;
  S1 (pMul rTMP rSG rACC) ;; S1 (pAdd rKEY rKS rTMP)

/-- The dot product of the record at base `b` with `z` (stored at cells `3, 4, …`). -/
def dotv (X : ℕ → ℤ) (n b : ℕ) : ℤ := ∑ u ∈ Finset.range n, X (b + u) * X (3 + u)

def DotW (Wb : ℕ) (X : ℕ → ℤ) (n b : ℕ) (sg ks : ℤ) : Prop :=
  wordLen (n : ℤ) ≤ Wb ∧ wordLen (b : ℤ) ≤ Wb ∧ wordLen sg ≤ Wb ∧ wordLen ks ≤ Wb ∧
  wordLen (dotv X n b) ≤ Wb ∧ wordLen (sg * dotv X n b) ≤ Wb ∧
  (∀ t ≤ n, wordLen ((b + t : ℕ) : ℤ) ≤ Wb ∧ wordLen ((3 + t : ℕ) : ℤ) ≤ Wb ∧
    wordLen (dotv X t b) ≤ Wb) ∧
  (∀ t < n, wordLen (X (b + t)) ≤ Wb ∧ wordLen (X (3 + t)) ≤ Wb ∧
    wordLen (X (b + t) * X (3 + t)) ≤ Wb)

@[simp] theorem toNat_lit7 : (7 : ℤ).toNat = 7 := rfl
@[simp] theorem toNat_lit8 : (8 : ℤ).toNat = 8 := rfl
@[simp] theorem toNat_lit9 : (9 : ℤ).toNat = 9 := rfl
@[simp] theorem toNat_lit10 : (10 : ℤ).toNat = 10 := rfl
@[simp] theorem toNat_lit11 : (11 : ℤ).toNat = 11 := rfl
@[simp] theorem toNat_lit12 : (12 : ℤ).toNat = 12 := rfl
@[simp] theorem toNat_lit13 : (13 : ℤ).toNat = 13 := rfl
@[simp] theorem toNat_lit14 : (14 : ℤ).toNat = 14 := rfl

theorem toNat_three_add (u : ℕ) : ((3 : ℤ) + (u : ℤ)).toNat = 3 + u := by omega

section SegA
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_segA (σ₁ : St) (i n b0 : ℕ) (sg ks : ℤ)
    (e1 : σ₁ 1 rI = i) (e2 : σ₁ 1 rN = n) (e3 : σ₁ 1 rB0 = b0) (e4 : σ₁ 1 rZERO = 0)
    (e5 : σ₁ 1 rTI = 2) (e6 : σ₁ 1 rONE = 1) (e7 : σ₁ 1 rSG = sg) (e8 : σ₁ 1 rKS = ks)
    (hK : 2 < K) (wb0 : wordLen (b0 : ℤ) ≤ Wb) (w0 : wordLen (0 : ℤ) ≤ Wb) (w2 : wordLen (2 : ℤ) ≤ Wb)
    (w3 : wordLen (3 : ℤ) ≤ Wb) (wi : wordLen (i : ℤ) ≤ Wb) (win : wordLen ((i * n : ℕ) : ℤ) ≤ Wb)
    (hD : DotW Wb (σ₁ 2) n (b0 + i * n) sg ks) :
    VT K low segA (fun σ => σ = σ₁)
      (fun _ σ' => Agr σ₁ σ' [rTMP, rBI, rACC, rT, rBASE, rBASE2, rTR, rA, rX, rY, rKEY] ∧
        σ' 1 rBI = ((b0 + i * n : ℕ) : ℤ) ∧
        σ' 1 rKEY = ks + sg * dotv (σ₁ 2) n (b0 + i * n))
      (fun _ => 9 * U K Wb + (n * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hD
  have t3 := toNat_three_add
  push_cast at win d2
  refine VT.costc (c := U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb +
    ((n * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + (U K Wb + U K Wb))))))))) ?_
    (by linarith)
  refine VT_step (VT_mul (K := K) (low := low) Wb rTMP rI rN (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e1, e2]; exact ⟨wi, d1⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rBI rB0 rTMP (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e1, e2, e3]; exact ⟨wb0, win⟩) ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rACC 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rT 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rBASE rBI rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e1, e2, e3, e4]; exact ⟨d2, w0⟩) ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rBASE2 3 (by norm_num) w3) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rTR rN rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e2, e4]; exact ⟨d1, w0⟩) ?_
  refine VT_stepG (VT_dotLoop (K := K) (low := low) Wb ((b0 + i * n : ℕ) : ℤ) 3 n
    (by positivity) (by norm_num)) ?_ (fun σ hσ => ?_)
  · norm_num [vupd_apply, e1, e2, e3, e4, e5, e6]
    simp only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, toNat_three_add]
    refine ⟨hK, d1, d2, w3, w2, fun t ht => ?_, fun t ht => d8 t ht⟩
    obtain ⟨a, b, c⟩ := d7 t ht
    exact ⟨a, by push_cast at b; exact b, c⟩
  obtain ⟨ha, hacc⟩ := hσ
  have hsg : σ 1 rSG = sg := by rw [ha.reg (by simp)]; simp [vupd_apply, e7]
  have hks : σ 1 rKS = ks := by rw [ha.reg (by simp)]; simp [vupd_apply, e8]
  have hbi : σ 1 rBI = ((b0 + i * n : ℕ) : ℤ) := by
    rw [ha.reg (by simp)]; simp [vupd_apply, e1, e2, e3]
  have hac : σ 1 rACC = dotv (σ₁ 2) n (b0 + i * n) := by
    rw [hacc]; simp only [vupd_apply]; norm_num
    simp only [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, toNat_three_add, dotv]
  refine VT_step (VT_mul (K := K) (low := low) Wb rTMP rSG rACC (by norm_num) (by norm_num)
    (by norm_num)) (by rw [hsg, hac]; exact ⟨d3, d5⟩) ?_
  refine VT_last (VT_add (K := K) (low := low) Wb rKEY rKS rTMP (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [hks, hsg, hac]; exact ⟨d4, d6⟩)
    (fun σ' e => ?_)
  subst e
  refine ⟨?_, ?_, ?_⟩
  · have h0 : Agr σ₁ σ [rTMP, rBI, rACC, rT, rBASE, rBASE2, rTR, rA, rX, rY, rKEY] := by
      refine Agr.trans ?_ (ha.mono (by simp))
      repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
    exact (h0.upd (by simp) _).upd (by simp) _
  · simp only [vupd_apply]; norm_num [hbi]
  · simp only [vupd_apply]; norm_num [hks, hsg, hac]

end SegA

/-! ## Segment B: code, dedupe index, guard -/

def segB : Block :=
  S1 (pSet rCODE 0) ;; S1 (pSet rPW 1) ;; S1 (pSet rCT 2) ;; S1 (pAdd rCB rBI rZERO) ;;
  S1 (pAdd rDELTA rDEL rZERO) ;; S1 (pSet rT 0) ;; S1 (pAdd rTR rM3 rZERO) ;; codeLoop ;;
  S1 (pMul rDI rKEY rPW) ;; S1 (pAdd rDI rDI rCODE) ;; S1 (pRd rTMP2 rTCA rKEY) ;;
  S1 (pAdd rTMP2 rTMP2 rGL)

/-- The base-3 code of the first `m` words of the record at base `b`. -/
def codev (X : ℕ → ℤ) (m b : ℕ) (δ : ℤ) : ℤ := ∑ u ∈ Finset.range m, dig (X (b + u)) δ * 3 ^ u

def CodeW (Wb : ℕ) (X : ℕ → ℤ) (m b : ℕ) (δ : ℤ) : Prop :=
  wordLen (m : ℤ) ≤ Wb ∧ wordLen δ ≤ Wb ∧ wordLen ((b : ℕ) : ℤ) ≤ Wb ∧
  (∀ t ≤ m, wordLen ((b + t : ℕ) : ℤ) ≤ Wb ∧ wordLen ((3 : ℤ) ^ t) ≤ Wb ∧
    wordLen (codev X t b δ) ≤ Wb) ∧
  (∀ t < m, wordLen (X (b + t)) ≤ Wb ∧ wordLen (X (b + t) + δ) ≤ Wb ∧
    wordLen (dig (X (b + t)) δ) ≤ Wb ∧ wordLen (dig (X (b + t)) δ * 3 ^ t) ≤ Wb)

section SegB
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_segB (σ₁ : St) (b m3 : ℕ) (δ key gl : ℤ)
    (e1 : σ₁ 1 rBI = b) (e2 : σ₁ 1 rDEL = δ) (e3 : σ₁ 1 rM3 = m3) (e4 : σ₁ 1 rZERO = 0)
    (e5 : σ₁ 1 rKEY = key) (e6 : σ₁ 1 rTCA = 10) (e7 : σ₁ 1 rGL = gl) (e8 : σ₁ 1 rONE = 1)
    (e9 : σ₁ 1 rTHREE = 3) (hK : 10 < K) (hkey : 0 ≤ key)
    (w0 : wordLen (0 : ℤ) ≤ Wb) (w1 : wordLen (1 : ℤ) ≤ Wb) (w2 : wordLen (2 : ℤ) ≤ Wb)
    (w3 : wordLen (3 : ℤ) ≤ Wb) (w10 : wordLen (10 : ℤ) ≤ Wb) (wk : wordLen key ≤ Wb)
    (wg : wordLen gl ≤ Wb) (wkp : wordLen (key * 3 ^ m3) ≤ Wb)
    (wc : wordLen (codev (σ₁ 2) m3 b δ) ≤ Wb)
    (wct : wordLen (σ₁ 10 key.toNat) ≤ Wb) (wctg : wordLen (σ₁ 10 key.toNat + gl) ≤ Wb)
    (hC : CodeW Wb (σ₁ 2) m3 b δ) :
    VT K low segB (fun σ => σ = σ₁)
      (fun _ σ' => Agr σ₁ σ' [rCODE, rPW, rCT, rCB, rDELTA, rT, rTR, rA, rX, rDI, rTMP2] ∧
        σ' 1 rDI = key * 3 ^ m3 + codev (σ₁ 2) m3 b δ ∧ σ' 1 rTMP2 = σ₁ 10 key.toNat + gl)
      (fun _ => 11 * U K Wb + (m3 * (7 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  refine VT.costc (c := U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb +
    ((m3 * (7 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + (U K Wb + (U K Wb + (U K Wb +
      U K Wb)))))))))) ) ?_ (by linarith)
  refine VT_step (VT_set (K := K) (low := low) Wb rCODE 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rPW 1 (by norm_num) w1) trivial ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rCT 2 (by norm_num) w2) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rCB rBI rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e1, e4]; exact ⟨c3, w0⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rDELTA rDEL rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e2, e4]; exact ⟨c2, w0⟩) ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rT 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rTR rM3 rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by norm_num [vupd_apply, e3, e4]; exact ⟨c1, w0⟩) ?_
  refine VT_stepG (VT_codeLoop (K := K) (low := low) Wb 2 b m3 δ) ?_ (fun σ hσ => ?_)
  · norm_num [vupd_apply, e1, e2, e3, e4, e8, e9]
    refine ⟨by omega, w2, c3, c1, c2, w3, fun t ht => ?_, fun t ht => c5 t ht⟩
    obtain ⟨a, b', c⟩ := c4 t ht
    exact ⟨a, b', c⟩
  obtain ⟨ha, hcode, hpw⟩ := hσ
  have hk : σ 1 rKEY = key := by rw [ha.reg (by simp)]; simp [vupd_apply, e5]
  have hca : σ 1 rTCA = 10 := by rw [ha.reg (by simp)]; simp [vupd_apply, e6]
  have hgl : σ 1 rGL = gl := by rw [ha.reg (by simp)]; simp [vupd_apply, e7]
  have hpw' : σ 1 rPW = 3 ^ m3 := by rw [hpw]; simp [vupd_apply]
  have hc' : σ 1 rCODE = codev (σ₁ 2) m3 b δ := by
    rw [hcode]; simp [vupd_apply, codev]
  have hf : ∀ t j, t ≠ 1 → σ t j = σ₁ t j := fun t j ht => by
    rw [ha.frame ht]; simp [vupd_apply, ht]
  refine VT_step (VT_mul (K := K) (low := low) Wb rDI rKEY rPW (by norm_num) (by norm_num)
    (by norm_num)) (by rw [hk, hpw']; exact ⟨wk, c4 m3 le_rfl |>.2.1⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rDI rDI rCODE (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [hk, hpw', hc']; exact ⟨wkp, wc⟩) ?_
  refine VT_step (VT_rd (K := K) (low := low) Wb rTMP2 rTCA rKEY (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [hk, hca]; rw [hf 10 _ (by norm_num)]
      exact ⟨by omega, hkey, w10, wk, wct⟩) ?_
  refine VT_last (VT_add (K := K) (low := low) Wb rTMP2 rTMP2 rGL (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [hk, hca, hgl]; rw [hf 10 _ (by norm_num)]; exact ⟨wct, wg⟩)
    (fun σ' e => ?_)
  subst e
  refine ⟨?_, ?_, ?_⟩
  · have h0 : Agr σ₁ σ [rCODE, rPW, rCT, rCB, rDELTA, rT, rTR, rA, rX, rDI, rTMP2] := by
      refine Agr.trans ?_ (ha.mono (by simp))
      repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
    repeat (first | apply Agr.upd | exact h0 | simp)
  · simp only [vupd_apply]; norm_num [hk, hpw', hc']
  · simp only [vupd_apply]; norm_num [hk, hca, hgl]; rw [hf 10 _ (by norm_num)]

end SegB

/-! ## Segment App: append the record to its key group -/

def ksApp : Block := S1 (pWr rC6 rNK rKEY) ;; S1 (pAdd rNK rNK rONE)

def segApp : Block :=
  S1 (pWr rTD rDI rONE) ;; S1 (pRd rC rTC rKEY) ;; S1 (pAdd rTMP rC rKO) ;;
  vIte rTMP Block.skip ksApp ;;
  S1 (pMul rKL rKEY rL) ;; S1 (pMul rTMP rC rN2) ;; S1 (pAdd rPOS rKL rTMP) ;;
  S1 (pSet rCT 7) ;; S1 (pSet rCB 0) ;; S1 (pAdd rWT rTM rZERO) ;; S1 (pAdd rWP rPOS rZERO) ;;
  S1 (pSet rDELTA 1) ;; S1 (pSet rT 0) ;; S1 (pAdd rTR rD rZERO) ;; mapLoop ;;
  S1 (pSet rCT 2) ;; S1 (pAdd rCB rBI rZERO) ;; S1 (pAdd rWP rPOS rD) ;;
  S1 (pAdd rDELTA rDEL rZERO) ;; S1 (pSet rT 0) ;; S1 (pAdd rTR rM3 rZERO) ;; mapLoop ;;
  S1 (pAdd rTMP rKL rC) ;; S1 (pWr rTO rTMP rI) ;; S1 (pAdd rC rC rONE) ;; S1 (pWr rTC rKEY rC)

theorem mapF_agr {G σ : St} {E : List ℕ} (h : Agr G σ E) {st : ℕ} (hst : st ≠ 1)
    (wt wp sb : ℕ) (δ : ℤ) (m : ℕ) :
    Agr (mapF G wt wp st sb δ m) (mapF σ wt wp st sb δ m) E := by
  intro t j htj
  simp only [mapF]
  split_ifs
  · rw [h.frame hst]
  · exact h t j htj

/-- The frames after appending: dedupe mark, key list, the string, origin and count. -/
def appG (σ : St) (TD TC TM TO : ℕ) (di key c L n2 d m3 b i nk : ℕ) (δ : ℤ) (new : Prop)
    [Decidable new] : St :=
  let G1 := vupd σ TD di 1
  let G2 := if new then vupd G1 6 nk key else G1
  let pos := key * L + c * n2
  let G3 := mapF G2 TM pos 7 0 1 d
  let G4 := mapF G3 TM (pos + d) 2 b δ m3
  vupd (vupd G4 TO (key * L + c) i) TC key ((c : ℤ) + 1)

def AppW (Wb : ℕ) (TD TC TM TO : ℕ) (di key c L n2 d m3 b i nk : ℕ) (ko : ℤ) : Prop :=
  wordLen (TD : ℤ) ≤ Wb ∧ wordLen (TC : ℤ) ≤ Wb ∧ wordLen (TM : ℤ) ≤ Wb ∧
  wordLen (TO : ℤ) ≤ Wb ∧ wordLen (di : ℤ) ≤ Wb ∧ wordLen (key : ℤ) ≤ Wb ∧
  wordLen (c : ℤ) ≤ Wb ∧ wordLen ((c : ℤ) + ko) ≤ Wb ∧ wordLen ko ≤ Wb ∧
  wordLen (nk : ℤ) ≤ Wb ∧ wordLen ((nk : ℤ) + 1) ≤ Wb ∧ wordLen (L : ℤ) ≤ Wb ∧
  wordLen (n2 : ℤ) ≤ Wb ∧ wordLen ((key * L : ℕ) : ℤ) ≤ Wb ∧ wordLen ((c * n2 : ℕ) : ℤ) ≤ Wb ∧
  wordLen (d : ℤ) ≤ Wb ∧ wordLen (m3 : ℤ) ≤ Wb ∧ wordLen (b : ℤ) ≤ Wb ∧
  wordLen (i : ℤ) ≤ Wb ∧ wordLen ((key * L + c : ℕ) : ℤ) ≤ Wb ∧ wordLen ((c + 1 : ℕ) : ℤ) ≤ Wb ∧
  (∀ t ≤ n2, wordLen ((key * L + c * n2 + t : ℕ) : ℤ) ≤ Wb) ∧
  (∀ t ≤ d, wordLen (t : ℤ) ≤ Wb) ∧ (∀ t ≤ m3, wordLen ((b + t : ℕ) : ℤ) ≤ Wb)

section SegApp
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_ksIte (σ₃ : St) (nk key : ℕ) (x : ℤ) (h1 : σ₃ 1 rTMP = x) (h2 : σ₃ 1 rC6 = 6)
    (h3 : σ₃ 1 rNK = nk) (h4 : σ₃ 1 rKEY = key) (h5 : σ₃ 1 rONE = 1) (hK : 6 < K)
    (wx : wordLen x ≤ Wb) (w6 : wordLen (6 : ℤ) ≤ Wb) (wn : wordLen (nk : ℤ) ≤ Wb)
    (wk : wordLen (key : ℤ) ≤ Wb) (w1 : wordLen (1 : ℤ) ≤ Wb) :
    VT K low (vIte rTMP Block.skip ksApp) (fun σ => σ = σ₃)
      (fun _ σ' => σ' = if x ≤ 0 then vupd (vupd σ₃ 6 nk key) 1 rNK ((nk : ℤ) + 1) else σ₃)
      (fun _ => U K Wb + 2 * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  refine VT_iteC Wb (by norm_num) ?_ ?_ (fun σ e => by rw [e, h1]; exact wx)
  · refine VT_pt (fun σ₀ ⟨e, hpos⟩ => ?_)
    subst e
    refine (VT_skip.conseq (fun _ _ => trivial) (fun σ σ' e e' => ?_) (fun _ _ => by
      show (0 : ℝ) ≤ 2 * U K Wb; linarith))
    rw [e', e]; rw [h1] at hpos; rw [if_neg (by omega)]
  · refine VT_pt (fun σ₀ ⟨e, hneg⟩ => ?_)
    subst e
    rw [h1] at hneg
    refine VT.costc (c := U K Wb + U K Wb) ?_ (by linarith)
    refine VT_step (VT_wr (K := K) (low := low) Wb rC6 rNK rKEY (by norm_num) (by norm_num)
      (by norm_num)) (by rw [h2, h3, h4]; exact ⟨by norm_num, by omega, by positivity, w6, wn, wk⟩) ?_
    refine VT_last (VT_add (K := K) (low := low) Wb rNK rNK rONE (by norm_num) (by norm_num)
      (by norm_num)) (by simp only [vupd_apply]; norm_num [h2, h3, h5]; exact ⟨wn, w1⟩)
      (fun σ' e => ?_)
    rw [e, if_pos hneg]
    simp only [vupd_apply]; norm_num [h2, h3, h4, h5]

theorem VT_segApp (σ₁ : St) (TD TC TM TO di key c L n2 d m3 b i nk : ℕ) (δ ko : ℤ)
    (e1 : σ₁ 1 rTD = TD) (e2 : σ₁ 1 rDI = di) (e3 : σ₁ 1 rONE = 1) (e4 : σ₁ 1 rTC = TC)
    (e5 : σ₁ 1 rKEY = key) (e6 : σ₁ 1 rKO = ko) (e7 : σ₁ 1 rC6 = 6) (e8 : σ₁ 1 rNK = nk)
    (e9 : σ₁ 1 rL = L) (e10 : σ₁ 1 rN2 = n2) (e11 : σ₁ 1 rTM = TM) (e12 : σ₁ 1 rZERO = 0)
    (e13 : σ₁ 1 rD = d) (e14 : σ₁ 1 rBI = b) (e15 : σ₁ 1 rDEL = δ) (e16 : σ₁ 1 rM3 = m3)
    (e17 : σ₁ 1 rTO = TO) (e18 : σ₁ 1 rI = i) (e19 : σ₁ 1 rTHREE = 3)
    (hc : σ₁ TC key = c) (hz : ∀ j, σ₁ 7 j = 0) (hd : n2 = d + m3)
    (hTD : 2 ≤ TD ∧ TD < K) (hTC : 2 ≤ TC ∧ TC < K) (hTM : 2 ≤ TM ∧ TM < K)
    (hTO : 2 ≤ TO ∧ TO < K) (h6 : 6 < K) (h7 : 7 < K)
    (n1 : TC ≠ TD) (n2' : TD ≠ 7) (n3 : TD ≠ 2) (n4 : TM ≠ 7) (n5 : TM ≠ 2) (n6 : TD ≠ 6)
    (w0 : wordLen (0 : ℤ) ≤ Wb) (w1 : wordLen (1 : ℤ) ≤ Wb) (w2 : wordLen (2 : ℤ) ≤ Wb)
    (w3 : wordLen (3 : ℤ) ≤ Wb) (w6 : wordLen (6 : ℤ) ≤ Wb) (w7 : wordLen (7 : ℤ) ≤ Wb)
    (wd : wordLen δ ≤ Wb)
    (wx : ∀ t < m3, wordLen (σ₁ 2 (b + t)) ≤ Wb ∧ wordLen (σ₁ 2 (b + t) + δ) ≤ Wb)
    (hW : AppW Wb TD TC TM TO di key c L n2 d m3 b i nk ko) :
    VT K low segApp (fun σ => σ = σ₁)
      (fun _ σ' => Agr (appG σ₁ TD TC TM TO di key c L n2 d m3 b i nk δ ((c : ℤ) + ko ≤ 0)) σ'
          [rC, rTMP, rKL, rPOS, rCT, rCB, rWT, rWP, rDELTA, rT, rTR, rA, rX, rNK] ∧
        σ' 1 rNK = if (c : ℤ) + ko ≤ 0 then (nk : ℤ) + 1 else nk)
      (fun _ => 26 * U K Wb +
        (d * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (m3 * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19, a20, a21, a22, a23, a24⟩ := hW
  have hU := U_nonneg (K := K) Wb
  have q1 : (1 : ℕ) ≠ TD := by omega
  have q2 : (1 : ℕ) ≠ TC := by omega
  have q3 : (1 : ℕ) ≠ TM := by omega
  have q4 : (1 : ℕ) ≠ TO := by omega
  refine VT.costc (c := (U K Wb + (U K Wb + (U K Wb + ((U K Wb + 2 * U K Wb) + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + ((d * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + (U K Wb + ((m3 * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + (U K Wb + (U K Wb + (U K Wb + U K Wb)))))))))))))))))))))))))) ?_ (by linarith)
  set G1 := vupd σ₁ TD di 1 with hG1
  refine VT_step (VT_wr (K := K) (low := low) Wb rTD rDI rONE (by norm_num) (by norm_num)
    (by norm_num)) (by rw [e1, e2, e3]; exact ⟨by positivity, by omega, by positivity, a1, a5, w1⟩) ?_
  refine VT_step (VT_rd (K := K) (low := low) Wb rC rTC rKEY (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [e1, e2, e3, e4, e5, n1, q1, q2]
      rw [hc]; exact ⟨by omega, a2, a6, a7⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rTMP rC rKO (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [e1, e2, e3, e4, e5, e6, n1, q1, q2]; rw [hc]
      exact ⟨a7, a9⟩) ?_
  refine VT_stepG (VT_ksIte (K := K) (low := low) Wb _ nk key ((c : ℤ) + ko)
    (by simp only [vupd_apply]; norm_num [*])
    (by simp only [vupd_apply]; norm_num [*])
    (by simp only [vupd_apply]; norm_num [*])
    (by simp only [vupd_apply]; norm_num [*])
    (by simp only [vupd_apply]; norm_num [*]) h6 a8 w6 a10 a6 w1) rfl (fun σ4 hσ4 => ?_)
  set new := (c : ℤ) + ko ≤ 0 with hnew
  set G2 := if new then vupd G1 6 nk key else G1 with hG2
  have hA4 : Agr G2 σ4 [rC, rTMP, rNK] := by
    rw [hσ4]; rw [hG2]
    have hF1 : vupd σ₁ (σ₁ 1 rTD).toNat (σ₁ 1 rDI).toNat (σ₁ 1 rONE) = G1 := by
      rw [e1, e2, e3, hG1]; simp
    split_ifs with hn
    · refine Agr.upd ?_ (by simp) _
      refine Agr.upd_both ?_ _ _ _
      refine Agr.upd (Agr.upd ?_ (by simp) _) (by simp) _
      rw [hF1]; exact Agr.refl _ _
    · refine Agr.upd (Agr.upd ?_ (by simp) _) (by simp) _
      rw [hF1]; exact Agr.refl _ _
  have hr4 : ∀ r, r ∉ [rC, rTMP, rNK] → σ4 1 r = σ₁ 1 r := fun r hr => by
    rw [hA4.reg hr, hG2, hG1]; split_ifs <;> simp [vupd_apply, q1]
  have hc4 : σ4 1 rC = c := by
    rw [hσ4]; split_ifs <;> simp only [vupd_apply] <;> norm_num [*]
  have hnk4 : σ4 1 rNK = if new then (nk : ℤ) + 1 else nk := by
    rw [hσ4]; split_ifs <;> simp only [vupd_apply] <;> norm_num [*]
  have f1 : σ4 1 rKEY = key := by rw [hr4 _ (by simp), e5]
  have f2 : σ4 1 rL = L := by rw [hr4 _ (by simp), e9]
  have f3 : σ4 1 rN2 = n2 := by rw [hr4 _ (by simp), e10]
  have f4 : σ4 1 rTM = TM := by rw [hr4 _ (by simp), e11]
  have f5 : σ4 1 rZERO = 0 := by rw [hr4 _ (by simp), e12]
  have f6 : σ4 1 rD = d := by rw [hr4 _ (by simp), e13]
  have f7 : σ4 1 rBI = b := by rw [hr4 _ (by simp), e14]
  have f8 : σ4 1 rDEL = δ := by rw [hr4 _ (by simp), e15]
  have f9 : σ4 1 rM3 = m3 := by rw [hr4 _ (by simp), e16]
  have f10 : σ4 1 rTO = TO := by rw [hr4 _ (by simp), e17]
  have f11 : σ4 1 rI = i := by rw [hr4 _ (by simp), e18]
  have f12 : σ4 1 rONE = 1 := by rw [hr4 _ (by simp), e3]
  have f13 : σ4 1 rTHREE = 3 := by rw [hr4 _ (by simp), e19]
  have f14 : σ4 1 rTC = TC := by rw [hr4 _ (by simp), e4]
  have hz4 : ∀ j, σ4 7 j = 0 := fun j => by
    rw [hA4.frame (by norm_num), hG2, hG1]; split_ifs <;> simp [vupd_apply, hz, n2'.symm]
  have hx4 : ∀ j, σ4 2 j = σ₁ 2 j := fun j => by
    rw [hA4.frame (by norm_num), hG2, hG1]; split_ifs <;> simp [vupd_apply, n3.symm]
  clear hσ4
  refine VT_step (VT_mul (K := K) (low := low) Wb rKL rKEY rL (by norm_num) (by norm_num)
    (by norm_num)) (by rw [f1, f2]; exact ⟨a6, a12⟩) ?_
  refine VT_step (VT_mul (K := K) (low := low) Wb rTMP rC rN2 (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [f3, hc4]; exact ⟨a7, a13⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rPOS rKL rTMP (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [f1, f2, f3, hc4]; push_cast at a14 a15; exact ⟨a14, a15⟩) ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rCT 7 (by norm_num) w7) trivial ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rCB 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rWT rTM rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [f4, f5]; exact ⟨a3, w0⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rWP rPOS rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [f1, f2, f3, f5, hc4]
      have := a22 0 (by omega); push_cast at this; exact ⟨by simpa using this, w0⟩) ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rDELTA 1 (by norm_num) w1) trivial ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rT 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rTR rD rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [f5, f6]; exact ⟨a16, w0⟩) ?_
  refine VT_stepG (VT_mapLoop (K := K) (low := low) Wb 7 0 TM (key * L + c * n2) d 1) ?_
    (fun σ6 hσ6 => ?_)
  · simp only [vupd_apply]; norm_num [f1, f2, f3, f4, f5, f6, f12, f13, hc4, hz4]
    have wl0 : 1 ≤ Wb := by simpa [wordLen_zero] using w0
    have wl1 : 2 ≤ Wb := by simpa [wordLen_one] using w1
    have hp0 := a22 0 (by omega); push_cast at hp0; simp only [add_zero] at hp0
    refine ⟨h7, hTM.1, hTM.2, fun h => n4 h.symm, w7, wl0, a3, hp0, a16, wl1, w3,
      fun t ht => ⟨a23 t ht, ?_⟩, fun t ht => ⟨wl0, wl1⟩⟩
    have := a22 t (by omega); push_cast at this; exact this
  set pos := key * L + c * n2 with hpos
  set G3 := mapF G2 TM pos 7 0 1 d with hG3
  have hA6 : Agr G3 σ6 [rC, rTMP, rNK, rKL, rPOS, rCT, rCB, rWT, rWP, rDELTA, rT, rTR, rA, rX] := by
    refine Agr.trans ?_ (hσ6.mono (by simp))
    refine mapF_agr ?_ (by norm_num) _ _ _ _ _
    refine Agr.trans (hA4.mono (by simp)) ?_
    repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
  have g6 : ∀ r, r ∉ [rA, rX, rT, rTR] → σ6 1 r = _ := fun r hr => by
    rw [hσ6.reg hr, mapF_ne _ _ _ _ _ _ _ _ (by omega)]
  have k1 : σ6 1 rPOS = (pos : ℤ) := by
    rw [g6 _ (by simp)]; simp only [vupd_apply]; norm_num [f1, f2, f3, hc4, hpos]
  have k2 : σ6 1 rKL = ((key * L : ℕ) : ℤ) := by
    rw [g6 _ (by simp)]; simp only [vupd_apply]; norm_num [f1, f2, f3, hc4]
  have k3 : σ6 1 rC = c := by
    rw [g6 _ (by simp)]; simp only [vupd_apply]; norm_num [hc4]
  have k4 : σ6 1 rWT = TM := by
    rw [g6 _ (by simp)]; simp only [vupd_apply]; norm_num [f4, f5]
  have k5 : σ6 1 rNK = if new then (nk : ℤ) + 1 else nk := by
    rw [g6 _ (by simp)]; simp only [vupd_apply]; norm_num [hnk4]
  have hG2r : ∀ r, G2 1 r = σ₁ 1 r := fun r => by
    rw [hG2, hG1]; split_ifs <;> simp [vupd_apply, q1]
  have hr6 : ∀ r, r ∉ [rC, rTMP, rNK, rKL, rPOS, rCT, rCB, rWT, rWP, rDELTA, rT, rTR, rA, rX] →
      σ6 1 r = σ₁ 1 r := fun r hr => by
    rw [hA6.reg hr, hG3, mapF_ne _ _ _ _ _ _ _ _ (by omega), hG2r]
  have hx6 : ∀ j, σ6 2 j = σ₁ 2 j := fun j => by
    rw [hA6.frame (by norm_num), hG3, mapF_ne _ _ _ _ _ _ _ _ (Ne.symm n5), ← hA4.frame (by norm_num),
      hx4]
  have m1 : σ6 1 rBI = b := by rw [hr6 _ (by simp), e14]
  have m2 : σ6 1 rZERO = 0 := by rw [hr6 _ (by simp), e12]
  have m3' : σ6 1 rD = d := by rw [hr6 _ (by simp), e13]
  have m4 : σ6 1 rDEL = δ := by rw [hr6 _ (by simp), e15]
  have m5 : σ6 1 rM3 = m3 := by rw [hr6 _ (by simp), e16]
  have m6 : σ6 1 rONE = 1 := by rw [hr6 _ (by simp), e3]
  have m7 : σ6 1 rTHREE = 3 := by rw [hr6 _ (by simp), e19]
  have hpd := a22 d (by omega); push_cast at hpd
  refine VT_step (VT_set (K := K) (low := low) Wb rCT 2 (by norm_num) w2) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rCB rBI rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [m1, m2]; exact ⟨a18, w0⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rWP rPOS rD (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [k1, m3']
      have := a22 0 (by omega); push_cast at this; simp only [add_zero] at this
      exact ⟨by rw [hpos]; push_cast; exact this, a16⟩) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rDELTA rDEL rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [m4, m2]; exact ⟨wd, w0⟩) ?_
  refine VT_step (VT_set (K := K) (low := low) Wb rT 0 (by norm_num) w0) trivial ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rTR rM3 rZERO (by norm_num) (by norm_num)
    (by norm_num)) (by simp only [vupd_apply]; norm_num [m5, m2]; exact ⟨a17, w0⟩) ?_
  refine VT_stepG (VT_mapLoop (K := K) (low := low) Wb 2 b TM (pos + d) m3 δ) ?_
    (fun σ8 hσ8 => ?_)
  · simp only [vupd_apply]; norm_num [m1, m2, m3', m4, m5, m6, m7, k1, k4, hx6]
    refine ⟨by omega, hTM.1, hTM.2, fun h => n5 h.symm, w2, a18, a3, ?_, a17, wd, w3,
      fun t ht => ⟨?_, ?_⟩, fun t ht => wx t ht⟩
    · rw [hpos]; push_cast; exact hpd
    · have := a24 t ht; push_cast at this; exact this
    · have := a22 (d + t) (by omega); push_cast at this; rw [hpos]; push_cast
      rw [add_assoc]; exact this
  set G4 := mapF G3 TM (pos + d) 2 b δ m3 with hG4
  have hA8 : Agr G4 σ8 [rC, rTMP, rNK, rKL, rPOS, rCT, rCB, rWT, rWP, rDELTA, rT, rTR, rA, rX] := by
    refine Agr.trans ?_ (hσ8.mono (by simp))
    refine mapF_agr ?_ (by norm_num) _ _ _ _ _
    refine Agr.trans hA6 ?_
    repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
  have g8 : ∀ r, r ∉ [rA, rX, rT, rTR] → σ8 1 r = _ := fun r hr => by
    rw [hσ8.reg hr, mapF_ne _ _ _ _ _ _ _ _ (by omega)]
  have p1 : σ8 1 rKL = ((key * L : ℕ) : ℤ) := by rw [g8 _ (by simp)]; simp only [vupd_apply]; norm_num [k2]
  have p2 : σ8 1 rC = c := by rw [g8 _ (by simp)]; simp only [vupd_apply]; norm_num [k3]
  have p3 : σ8 1 rNK = if new then (nk : ℤ) + 1 else nk := by
    rw [g8 _ (by simp)]; simp only [vupd_apply]; norm_num [k5]
  have hr8 : ∀ r, r ∉ [rC, rTMP, rNK, rKL, rPOS, rCT, rCB, rWT, rWP, rDELTA, rT, rTR, rA, rX] →
      σ8 1 r = σ₁ 1 r := fun r hr => by
    rw [hA8.reg hr, hG4, mapF_ne _ _ _ _ _ _ _ _ (by omega), hG3, mapF_ne _ _ _ _ _ _ _ _ (by omega),
      hG2r]
  have p4 : σ8 1 rTO = TO := by rw [hr8 _ (by simp), e17]
  have p5 : σ8 1 rI = i := by rw [hr8 _ (by simp), e18]
  have p6 : σ8 1 rONE = 1 := by rw [hr8 _ (by simp), e3]
  have p7 : σ8 1 rTC = TC := by rw [hr8 _ (by simp), e4]
  have p8 : σ8 1 rKEY = key := by rw [hr8 _ (by simp), e5]
  push_cast at a20 a21 a14
  refine VT_step (VT_add (K := K) (low := low) Wb rTMP rKL rC (by norm_num) (by norm_num)
    (by norm_num)) (by rw [p1, p2]; push_cast; exact ⟨a14, a7⟩) ?_
  refine VT_step (VT_wr (K := K) (low := low) Wb rTO rTMP rI (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [p1, p2, p4, p5]
      (try and_intros) <;> first | assumption | omega | positivity) ?_
  refine VT_step (VT_add (K := K) (low := low) Wb rC rC rONE (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [p1, p2, p4, p5, p6, q4]
      (try and_intros) <;> first | assumption | omega | positivity) ?_
  refine VT_last (VT_wr (K := K) (low := low) Wb rTC rKEY rC (by norm_num) (by norm_num)
    (by norm_num)) (by
      simp only [vupd_apply]; norm_num [p1, p2, p4, p5, p6, p7, p8, q4, q2]
      (try and_intros) <;> first | assumption | omega | positivity)
    (fun σ' e => ?_)
  subst e
  refine ⟨?_, ?_⟩
  · simp only [vupd_apply]; norm_num [p1, p2, p4, p5, p6, p7, p8, q4]
    have hx : ((key : ℤ) * L + c).toNat = key * L + c := by
      rw [show (key : ℤ) * L + c = ((key * L + c : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    rw [hx]
    show Agr (vupd (vupd G4 TO (key * L + c) i) TC key ((c : ℤ) + 1)) _ _
    refine Agr.upd_both (Agr.upd (Agr.upd_both (Agr.upd (hA8.mono ?_) ?_ _) _ _ _) ?_ _) _ _ _ <;>
      simp
  · simp only [vupd_apply]; norm_num [p1, p2, p3, p4, p5, p6, p7, p8, q2, q4]; rfl

end SegApp

/-! ## The pass body -/

def passInner : Block := S1 (pRd rTMP rTD rDI) ;; vIte rTMP Block.skip segApp

def passBody : Block := segA ;; segB ;; vIte rTMP2 passInner Block.skip

def passLoop : Block := vFor rI rIR rONE passBody

theorem appG_agr {G σ : St} {E : List ℕ} (h : Agr G σ E) (TD TC TM TO di key c L n2 d m3 b i nk : ℕ)
    (δ : ℤ) (new : Prop) [Decidable new] :
    Agr (appG G TD TC TM TO di key c L n2 d m3 b i nk δ new)
      (appG σ TD TC TM TO di key c L n2 d m3 b i nk δ new) E := by
  unfold appG
  refine Agr.upd_both (Agr.upd_both (mapF_agr (mapF_agr ?_ (by norm_num) _ _ _ _ _)
    (by norm_num) _ _ _ _ _) _ _ _) _ _ _
  split_ifs
  · exact Agr.upd_both (Agr.upd_both h _ _ _) _ _ _
  · exact Agr.upd_both h _ _ _

/-- Parameters of one pass (left or right). -/
structure PassP where
  n : ℕ
  m3 : ℕ
  d : ℕ
  n2 : ℕ
  L : ℕ
  b0 : ℕ
  δ : ℤ
  sg : ℤ
  ks : ℤ
  gl : ℤ
  ko : ℤ
  TD : ℕ
  TC : ℕ
  TM : ℕ
  TO : ℕ

def PassRegs (p : PassP) (σ : St) : Prop :=
  σ 1 rN = p.n ∧ σ 1 rM3 = p.m3 ∧ σ 1 rD = p.d ∧ σ 1 rN2 = p.n2 ∧ σ 1 rL = p.L ∧
  σ 1 rB0 = p.b0 ∧ σ 1 rDEL = p.δ ∧ σ 1 rSG = p.sg ∧ σ 1 rKS = p.ks ∧ σ 1 rGL = p.gl ∧
  σ 1 rKO = p.ko ∧ σ 1 rTD = p.TD ∧ σ 1 rTC = p.TC ∧ σ 1 rTM = p.TM ∧ σ 1 rTO = p.TO ∧
  σ 1 rTCA = 10 ∧ σ 1 rC6 = 6 ∧ σ 1 rZERO = 0 ∧ σ 1 rTI = 2 ∧ σ 1 rONE = 1 ∧ σ 1 rTHREE = 3

abbrev Ebody : List ℕ := [rTMP, rBI, rACC, rT, rBASE, rBASE2, rTR, rA, rX, rY, rKEY, rCODE, rPW,
  rCT, rCB, rDELTA, rDI, rTMP2, rC, rKL, rPOS, rWT, rWP, rNK]

/-- The key of record `i` of a pass. -/
def keyOf (p : PassP) (X : ℕ → ℤ) (i : ℕ) : ℤ := p.ks + p.sg * dotv X p.n (p.b0 + i * p.n)

/-- The code of record `i` of a pass. -/
def codeOf (p : PassP) (X : ℕ → ℤ) (i : ℕ) : ℤ := codev X p.m3 (p.b0 + i * p.n) p.δ

/-- The dedupe index of record `i`. -/
def diOf (p : PassP) (X : ℕ → ℤ) (i : ℕ) : ℕ := (keyOf p X i * 3 ^ p.m3 + codeOf p X i).toNat

section Body
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

def loopC (K Wb m k : ℕ) : ℝ := m * (k * U K Wb + oFor K Wb) + 2 * oFor K Wb

def bodyCost (K Wb n m3 d : ℕ) : ℝ :=
  (9 * U K Wb + loopC K Wb n 6) + ((11 * U K Wb + loopC K Wb m3 7) +
    (U K Wb + (U K Wb + (U K Wb + (26 * U K Wb + loopC K Wb d 6 + loopC K Wb m3 6)))))

theorem VT_passBody (p : PassP) (σ₁ : St) (i nk : ℕ) (hR : PassRegs p σ₁) (ei : σ₁ 1 rI = i)
    (enk : σ₁ 1 rNK = nk) (hK : 14 < K)
    (hTD : 2 ≤ p.TD ∧ p.TD < K) (hTC : 2 ≤ p.TC ∧ p.TC < K) (hTM : 2 ≤ p.TM ∧ p.TM < K)
    (hTO : 2 ≤ p.TO ∧ p.TO < K)
    (n1 : p.TC ≠ p.TD) (n2' : p.TD ≠ 7) (n3 : p.TD ≠ 2) (n4 : p.TM ≠ 7) (n5 : p.TM ≠ 2)
    (n6 : p.TD ≠ 6) (hd : p.n2 = p.d + p.m3)
    (hkey : 0 ≤ keyOf p (σ₁ 2) i) (hz : ∀ j, σ₁ 7 j = 0)
    (hc0 : 0 ≤ σ₁ p.TC (keyOf p (σ₁ 2) i).toNat)
    (hcode : 0 ≤ codeOf p (σ₁ 2) i)
    (w0 : wordLen (0 : ℤ) ≤ Wb) (w1 : wordLen (1 : ℤ) ≤ Wb) (w2 : wordLen (2 : ℤ) ≤ Wb)
    (w3 : wordLen (3 : ℤ) ≤ Wb) (w6 : wordLen (6 : ℤ) ≤ Wb) (w7 : wordLen (7 : ℤ) ≤ Wb)
    (w10 : wordLen (10 : ℤ) ≤ Wb)
    (wi : wordLen (i : ℤ) ≤ Wb) (win : wordLen ((i * p.n : ℕ) : ℤ) ≤ Wb)
    (wb0 : wordLen (p.b0 : ℤ) ≤ Wb)
    (hD : DotW Wb (σ₁ 2) p.n (p.b0 + i * p.n) p.sg p.ks)
    (hC : CodeW Wb (σ₁ 2) p.m3 (p.b0 + i * p.n) p.δ)
    (wk : wordLen (keyOf p (σ₁ 2) i) ≤ Wb) (wg : wordLen p.gl ≤ Wb)
    (wkp : wordLen (keyOf p (σ₁ 2) i * 3 ^ p.m3) ≤ Wb)
    (wc : wordLen (codeOf p (σ₁ 2) i) ≤ Wb)
    (wct : wordLen (σ₁ 10 (keyOf p (σ₁ 2) i).toNat) ≤ Wb)
    (wctg : wordLen (σ₁ 10 (keyOf p (σ₁ 2) i).toNat + p.gl) ≤ Wb)
    (wdl : wordLen (σ₁ p.TD (diOf p (σ₁ 2) i)) ≤ Wb)
    (hA : AppW Wb p.TD p.TC p.TM p.TO (diOf p (σ₁ 2) i) (keyOf p (σ₁ 2) i).toNat
      (σ₁ p.TC (keyOf p (σ₁ 2) i).toNat).toNat p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.ko) :
    VT K low passBody (fun σ => σ = σ₁)
      (fun _ σ' =>
        (¬(0 < σ₁ 10 (keyOf p (σ₁ 2) i).toNat + p.gl ∧ σ₁ p.TD (diOf p (σ₁ 2) i) ≤ 0) →
          Agr σ₁ σ' Ebody ∧ σ' 1 rNK = nk) ∧
        ((0 < σ₁ 10 (keyOf p (σ₁ 2) i).toNat + p.gl ∧ σ₁ p.TD (diOf p (σ₁ 2) i) ≤ 0) →
          Agr (appG σ₁ p.TD p.TC p.TM p.TO (diOf p (σ₁ 2) i) (keyOf p (σ₁ 2) i).toNat
            (σ₁ p.TC (keyOf p (σ₁ 2) i).toNat).toNat p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ
            (((σ₁ p.TC (keyOf p (σ₁ 2) i).toNat).toNat : ℤ) + p.ko ≤ 0)) σ' Ebody ∧
          σ' 1 rNK = if ((σ₁ p.TC (keyOf p (σ₁ 2) i).toNat).toNat : ℤ) + p.ko ≤ 0
            then (nk : ℤ) + 1 else nk))
      (fun _ => bodyCost K Wb p.n p.m3 p.d) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
    r20, r21⟩ := hR
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  set X := σ₁ 2 with hX
  set key := keyOf p X i with hkeyd
  set di := diOf p X i with hdi
  set c := (σ₁ p.TC key.toNat).toNat with hcd
  have hcc : σ₁ p.TC key.toNat = c := by rw [hcd]; exact (Int.toNat_of_nonneg hc0).symm
  refine VT.costc (c := (9 * U K Wb + (p.n * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) +
    ((11 * U K Wb + (p.m3 * (7 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) +
    (U K Wb + (U K Wb + (U K Wb + (26 * U K Wb + (p.d * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (p.m3 * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb))))))) ?_
    (le_of_eq (by unfold bodyCost loopC; ring))
  refine VT_stepG (VT_segA (K := K) (low := low) Wb σ₁ i p.n p.b0 p.sg p.ks ei r1 r6 r18 r19 r20
    r8 r9 (by omega) wb0 w0 w2 w3 wi win hD) rfl (fun σA hA' => ?_)
  obtain ⟨aA, bA, kA⟩ := hA'
  have fA : ∀ t j, t ≠ 1 → σA t j = σ₁ t j := fun t j ht => aA.frame ht j
  have gA : ∀ r, r ∉ [rTMP, rBI, rACC, rT, rBASE, rBASE2, rTR, rA, rX, rY, rKEY] →
      σA 1 r = σ₁ 1 r := fun r hr => aA.reg hr
  have hXA : σA 2 = X := funext fun j => fA 2 j (by norm_num)
  refine VT_stepG (VT_segB (K := K) (low := low) Wb σA (p.b0 + i * p.n) p.m3 p.δ key p.gl
    bA (by rw [gA _ (by simp), r7]) (by rw [gA _ (by simp), r2]) (by rw [gA _ (by simp), r18])
    kA (by rw [gA _ (by simp), r16]) (by rw [gA _ (by simp), r10]) (by rw [gA _ (by simp), r20])
    (by rw [gA _ (by simp), r21]) (by omega) hkey w0 w1 w2 w3 w10 wk wg wkp
    (by rw [hXA]; exact wc) (by rw [fA 10 _ (by norm_num)]; exact wct)
    (by rw [fA 10 _ (by norm_num)]; exact wctg) (by rw [hXA]; exact hC)) rfl (fun σB hB' => ?_)
  obtain ⟨aB, dB, gB⟩ := hB'
  rw [hXA] at dB
  rw [fA 10 _ (by norm_num)] at gB
  have aAB : Agr σ₁ σB Ebody := (aA.mono (by simp)).trans (aB.mono (by simp))
  have fB : ∀ t j, t ≠ 1 → σB t j = σ₁ t j := fun t j ht => aAB.frame ht j
  have gB' : ∀ r, r ∉ Ebody → σB 1 r = σ₁ 1 r := fun r hr => aAB.reg hr
  have hdiB : (σB 1 rDI).toNat = di := by rw [dB]; rfl
  have hcApp : 0 ≤ (26 * U K Wb + (p.d * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (p.m3 * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) := by positivity
  have hrnk : σB 1 rNK = nk := by rw [aB.reg (by simp), gA _ (by simp), enk]
  refine VT_iteC Wb (r := rTMP2) (by norm_num) ?_ ?_ (fun σ e => by rw [e, gB]; exact wctg)
  · refine VT_pt (fun σ0 ⟨e, hpos⟩ => ?_)
    subst e
    rw [gB] at hpos
    have hTD1 : p.TD ≠ 1 := by have := hTD.1; omega
    have h0 : 0 ≤ σ0 1 rDI := by rw [dB]; exact add_nonneg (mul_nonneg hkey (by positivity)) hcode
    have h1 : σ0 1 rDI = (di : ℤ) := by rw [← hdiB, Int.toNat_of_nonneg h0]
    refine VT_stepG (VT_rd (K := K) (low := low) Wb rTMP rTD rDI (by norm_num) (by norm_num)
      (by norm_num)) (by
        have hTD1 : p.TD ≠ 1 := by have := hTD.1; omega
        rw [gB' rTD (by simp), r12, hdiB, Int.toNat_natCast, fB _ _ hTD1]
        have h0 : 0 ≤ σ0 1 rDI := by rw [dB]; exact add_nonneg (mul_nonneg hkey (by positivity)) hcode
        have h1 : σ0 1 rDI = (di : ℤ) := by rw [← hdiB, Int.toNat_of_nonneg h0]
        exact ⟨Nat.cast_nonneg _, by exact_mod_cast hTD.2, h0, hA.1, by rw [h1]; exact hA.2.2.2.2.1,
          wdl⟩) (fun σC hσC => ?_)
    have hTv : σC 1 rTMP = σ₁ p.TD di := by
      rw [hσC, vupd_apply, if_pos ⟨rfl, rfl⟩, gB' rTD (by simp), r12, hdiB, Int.toNat_natCast,
        fB _ _ hTD1]
    have aC : Agr σ₁ σC Ebody := by rw [hσC]; exact aAB.upd (by simp) _
    have gC : ∀ r, r ∉ Ebody → σC 1 r = σ₁ 1 r := fun r hr => aC.reg hr
    have fC : ∀ t j, t ≠ 1 → σC t j = σ₁ t j := fun t j ht => aC.frame ht j
    have hnkC : σC 1 rNK = nk := by rw [hσC, vupd_apply, if_neg (by norm_num), hrnk]
    have hdiC : σC 1 rDI = (di : ℤ) := by rw [hσC, vupd_apply, if_neg (by norm_num), h1]
    have hkeyC : σC 1 rKEY = (key.toNat : ℤ) := by
      rw [hσC, vupd_apply, if_neg (by norm_num), aB.reg (by simp), kA, Int.toNat_of_nonneg hkey]; rfl
    have hbiC : σC 1 rBI = ((p.b0 + i * p.n : ℕ) : ℤ) := by
      rw [hσC, vupd_apply, if_neg (by norm_num), aB.reg (by simp), bA]
    clear hσC
    refine VT_iteC Wb (r := rTMP) (by norm_num) ?_ ?_ (fun σ e => by rw [e, hTv]; exact wdl)
    · refine VT_pt (fun σ1 ⟨e, hpos'⟩ => ?_)
      subst e
      rw [hTv] at hpos'
      refine (VT_done ?_).costc (by positivity)
      refine ⟨fun _ => ⟨aC, hnkC⟩, fun h => absurd h.2 (not_le.mpr hpos')⟩
    · refine VT_pt (fun σ1 ⟨e, hneg'⟩ => ?_)
      subst e
      rw [hTv] at hneg'
      have hX2 : ∀ t, σ1 2 t = X t := fun t => fC 2 t (by norm_num)
      refine VT_last (VT_segApp (K := K) (low := low) Wb σ1 p.TD p.TC p.TM p.TO di key.toNat c
        p.L p.n2 p.d p.m3 (p.b0 + i * p.n) i nk p.δ p.ko
        (by rw [gC _ (by simp)]; exact r12) hdiC (by rw [gC _ (by simp)]; exact r20)
        (by rw [gC _ (by simp)]; exact r13) hkeyC (by rw [gC _ (by simp)]; exact r11)
        (by rw [gC _ (by simp)]; exact r17) hnkC (by rw [gC _ (by simp)]; exact r5)
        (by rw [gC _ (by simp)]; exact r4) (by rw [gC _ (by simp)]; exact r14)
        (by rw [gC _ (by simp)]; exact r18) (by rw [gC _ (by simp)]; exact r3) hbiC
        (by rw [gC _ (by simp)]; exact r7) (by rw [gC _ (by simp)]; exact r2)
        (by rw [gC _ (by simp)]; exact r15) (by rw [gC _ (by simp)]; exact ei)
        (by rw [gC _ (by simp)]; exact r21)
        (by rw [fC _ _ (by have := hTC.1; omega)]; exact hcc)
        (fun j => by rw [fC _ _ (by norm_num)]; exact hz j) hd hTD hTC hTM hTO (by omega) (by omega)
        n1 n2' n3 n4 n5 n6 w0 w1 w2 w3 w6 w7 hC.2.1
        (fun t ht => by simp only [hX2]; exact ⟨(hC.2.2.2.2 t ht).1, (hC.2.2.2.2 t ht).2.1⟩) hA)
        rfl (fun σ' h => ?_)
      refine ⟨fun hn => absurd ⟨hpos, hneg'⟩ hn, fun _ => ⟨?_, h.2⟩⟩
      exact (appG_agr aC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans (h.1.mono (by simp))
  · refine VT_pt (fun σ0 ⟨e, hneg⟩ => ?_)
    subst e
    rw [gB] at hneg
    refine (VT_done ?_).costc (by positivity)
    refine ⟨fun _ => ⟨aAB, hrnk⟩, fun h => absurd h.1 (not_lt.mpr hneg)⟩

end Body

end L28
end SubsetSumPartialMatch.SubsetSum


