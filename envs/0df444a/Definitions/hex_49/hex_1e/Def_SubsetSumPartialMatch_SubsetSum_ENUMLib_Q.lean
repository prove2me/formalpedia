-- Prove2me | Definitions.hex_49.hex_1e.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_Q
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_Q
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:52:16.012449+00:00
-- url     : https://prove2.me/theorems/491e1681-2745-53fe-aa86-ee51696938cb
-- title:
--   ENUM library Q: the bucket counting pass
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. A RAM pass that computes, for every element of the second half list, the sizes of the buckets $(P-u_2)\bmod P$ and $(2P-1-u_2)\bmod P$ that may contain a partner; the total is the scan count compared with the cap.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_f6.hex_48.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_G
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def cntOps : List Op := [.mul 20 68 21, .add 20 20 22, .mod 20 20 23, .div 25 20 26,
  .mul 27 69 35, .sub 27 34 27, .mul 27 27 36, .sub 29 36 25, .mod 29 29 36, .add 29 27 29,
  .sub 31 37 25, .mod 31 31 36, .add 31 27 31, .rd 40 30 29, .add 39 39 40, .rd 40 30 31,
  .mul 40 40 38, .add 39 39 40]

def cntS : Stm := Stm.forS 90 16 11 (.seq hdS (.ops cntOps))

def cntScr : List ℕ := [16, 20, 25, 27, 29, 31, 39, 40, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71,
  72, 73, 74, 75, 77, 78, 88, 90]

section CNT
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem cntOps_run (x : St) (CF : ℕ) (h30 : x 1 30 = CF) (hC1 : CF ≠ 1) (Xv : ℕ)
    (hX : (x 1 68 * x 1 21 + x 1 22) % x 1 23 = Xv) (Av Bv : ℕ)
    (hA : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 36 - (Xv : ℤ) / x 1 26) % x 1 36 = Av)
    (hB : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 37 - (Xv : ℤ) / x 1 26) % x 1 36 = Bv) :
    (∀ r, r ∉ [20, 25, 27, 29, 31, 39, 40] → (runOps low cntOps x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low cntOps x) t i = x t i) ∧
    (runOps low cntOps x) 1 39 = x 1 39 + x CF Av + x CF Bv * x 1 38 := by
  have a2 : (1 : ℕ) ≠ CF := Ne.symm hC1
  simp only [cntOps, runOps, Op.sem]
  refine ⟨fun r hr => ?_, fun t i ht => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2]
  · simp [vupd_apply, ht]
  · simp only [vupd_apply, h30, hC1, a2, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true,
      false_and, and_false, Int.toNat_natCast, hX]
    simp only [hA, hB, Int.toNat_natCast]
    try ring

theorem cntOps_ok (x : St) (CF : ℕ) (h30 : x 1 30 = CF) (hC1 : CF ≠ 1) (hCK : CF < K) (Xv : ℕ)
    (hX : (x 1 68 * x 1 21 + x 1 22) % x 1 23 = Xv) (Av Bv : ℕ)
    (hA : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 36 - (Xv : ℤ) / x 1 26) % x 1 36 = Av)
    (hB : (x 1 34 - x 1 69 * x 1 35) * x 1 36 + (x 1 37 - (Xv : ℤ) / x 1 26) % x 1 36 = Bv)
    (V : ℕ) (hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb)
    (v1 : |x 1 68| ≤ V) (v2 : |x 1 21| ≤ V) (v3 : |x 1 68 * x 1 21| ≤ V) (v4 : |x 1 22| ≤ V)
    (v5 : |x 1 68 * x 1 21 + x 1 22| ≤ V) (v6 : |x 1 23| ≤ V) (v7 : Xv ≤ V) (v8 : |x 1 26| ≤ V)
    (v9 : |x 1 69| ≤ V) (v10 : |x 1 35| ≤ V) (v11 : |x 1 69 * x 1 35| ≤ V) (v12 : |x 1 34| ≤ V)
    (v13 : |x 1 34 - x 1 69 * x 1 35| ≤ V) (v14 : |x 1 36| ≤ V)
    (v15 : |(x 1 34 - x 1 69 * x 1 35) * x 1 36| ≤ V) (v16 : |(Xv : ℤ) / x 1 26| ≤ V)
    (v17 : |x 1 36 - (Xv : ℤ) / x 1 26| ≤ V) (v18 : |(x 1 36 - (Xv : ℤ) / x 1 26) % x 1 36| ≤ V)
    (v19 : Av ≤ V) (v20 : |x 1 37| ≤ V) (v21 : |x 1 37 - (Xv : ℤ) / x 1 26| ≤ V)
    (v22 : |(x 1 37 - (Xv : ℤ) / x 1 26) % x 1 36| ≤ V) (v23 : Bv ≤ V) (v24 : CF ≤ V)
    (v25 : |x CF Av| ≤ V) (v26 : |x 1 39| ≤ V) (v27 : |x 1 39 + x CF Av| ≤ V) (v28 : |x CF Bv| ≤ V)
    (v29 : |x 1 38| ≤ V) (v30 : |x CF Bv * x 1 38| ≤ V) :
    okOps K Wb low cntOps x := by
  have a2 : (1 : ℕ) ≠ CF := Ne.symm hC1
  simp only [cntOps, okOps, Op.ok, Op.sem, vupd_apply]
  simp only [h30, hC1, a2, Nat.reduceEqDiff, ↓reduceIte, and_true, false_and, true_and, and_false,
    Int.toNat_natCast, hX]
  try simp only [hA, hB, Int.toNat_natCast, ↓reduceIte]
  repeat' apply And.intro
  all_goals first
    | (apply hb; assumption)
    | omega
    | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)

set_option maxHeartbeats 8000000 in
theorem Sem_cnt (n t0 tl b0 bl N1 N2 TC OF ZT V Zmax CF p q gw gm P P2m1 tw : ℕ) (Zf : ℕ → ℤ)
    (tcf Xf Af Bbf Bf : ℕ → ℕ) (sα c0 : ℤ) (σ : St)
    (hdis : t0 + tl ≤ b0 ∨ b0 + bl ≤ t0) (hn1 : t0 + tl ≤ n) (hn2 : b0 + bl ≤ n)
    (hOF : 2 ≤ OF) (hOFK : OF < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K) (hTC : 2 ≤ TC) (hTCK : TC < K)
    (hCF : 2 ≤ CF) (hCFK : CF < K)
    (dOZ : OF ≠ ZT) (dOT : OF ≠ TC) (dOC : OF ≠ CF)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (hTCf : ∀ k < N2, σ TC (k / 2 ^ bl) = tcf k ∧ tcf k < 3 ^ tl)
    (hC : ∀ b, σ CF b = (blist Bf N1 b).length)
    (hXf : ∀ k < N2, (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα + c0) % (p : ℤ) = Xf k)
    (hAf : ∀ k < N2, ((gw : ℤ) - (tnz tl (tcf k) : ℤ) * gm) * P + ((P : ℤ) - (Xf k : ℤ) / q) % P = Af k)
    (hBf : ∀ k < N2, ((gw : ℤ) - (tnz tl (tcf k) : ℤ) * gm) * P + ((P2m1 : ℤ) - (Xf k : ℤ) / q) % P = Bbf k)
    (hKV : ∀ k < N2, |hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl)| + |sα| +
      |hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα| + |c0| + p + q + tnz tl (tcf k) + gm +
      tnz tl (tcf k) * gm + gw + |(gw : ℤ) - (tnz tl (tcf k) : ℤ) * gm| + P +
      |((gw : ℤ) - (tnz tl (tcf k) : ℤ) * gm) * P| + P2m1 + Af k + Bbf k + Xf k + tw ≤ V)
    (hcV : (N2 + 1) * (N1 + N1 * tw) ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ tl + 2 ^ bl + N2 + n + OF + ZT + TC + Zmax + 4 + 2 * (n * Zmax) + 2 * n + CF +
      bl + tl + b0 + t0 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h67 : σ 1 67 = OF) (h76 : σ 1 76 = ZT) (h91 : σ 1 91 = ((2 ^ bl : ℕ) : ℤ))
    (h92 : σ 1 92 = TC) (h93 : σ 1 93 = t0) (h94 : σ 1 94 = tl) (h95 : σ 1 95 = b0)
    (h96 : σ 1 96 = bl) (h97 : σ 1 97 = 0) (h21 : σ 1 21 = sα) (h22 : σ 1 22 = c0)
    (h23 : σ 1 23 = p) (h26 : σ 1 26 = q) (h30 : σ 1 30 = CF) (h34 : σ 1 34 = gw)
    (h35 : σ 1 35 = gm) (h36 : σ 1 36 = P) (h37 : σ 1 37 = P2m1) (h38 : σ 1 38 = tw)
    (h39 : σ 1 39 = 0) (h90 : σ 1 90 = 0) (h16 : σ 1 16 = ((N2 : ℕ) : ℤ)) :
    Sem K Wb low cntS σ (fun y =>
      y 1 39 = ((∑ k ∈ Finset.range N2,
        ((blist Bf N1 (Af k)).length + (blist Bf N1 (Bbf k)).length * tw) : ℕ) : ℤ) ∧
      (∀ t i, t ≠ 1 → t ≠ OF → y t i = σ t i) ∧
      (∀ r, r ∉ cntScr → y 1 r = σ 1 r))
      ((N2 + 1) * ((12 * U K Wb + (((tl : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((bl : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb))) + 18 * U K Wb) +
        3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hVa : N2 + n + OF + ZT + TC + Zmax + 4 + CF + bl + tl + b0 + t0 ≤ V := by
    linarith only [hV, Nat.zero_le (3 ^ tl), Nat.zero_le (2 ^ bl), Nat.zero_le (2 * (n * Zmax))]
  have hW2 : 2 ≤ Wb := two_le_Wb hVW (by omega)
  let cntf : ℕ → ℕ := fun k => (blist Bf N1 (Af k)).length + (blist Bf N1 (Bbf k)).length * tw
  have hcf : ∀ k, cntf k ≤ N1 + N1 * tw := fun k =>
    Nat.add_le_add (blist_length_le _ _ _) (Nat.mul_le_mul_right _ (blist_length_le _ _ _))
  let J : ℕ → St → Prop := fun k y =>
    y 1 39 = ((∑ j ∈ Finset.range k, cntf j : ℕ) : ℤ) ∧
    (∀ t i, t ≠ 1 → t ≠ OF → y t i = σ t i) ∧
    (∀ r, r ∉ cntScr → y 1 r = σ 1 r)
  refine Sem.cost_mono (Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ N2 0 le_rfl J _ (by clear * - hU; positivity) σ _ ?hJ ?h0 h16 h90 h11
    (wlV hVW (by rw [zero_add, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (by omega : N2 ≤ V)))
    (wlV hVW (by rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; exact_mod_cast (by omega : N2 ≤ V)))
    (wlV hVW (by norm_num; omega)) ?hbody ?hexit) le_rfl
  case hJ =>
    rintro k x v w ⟨j1, j4, j5⟩
    refine ⟨by rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide)]; exact j1,
      fun t i ht a => by rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact j4 t i ht a,
      fun r hr => ?_⟩
    have a1 : r ≠ 16 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 90 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j5 r hr
  case h0 =>
    exact ⟨by rw [h39]; simp, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  case hexit =>
    rintro x hx _ _ _
    exact hx
  case hbody =>
    rintro k x hk ⟨j1, j4, j5⟩ hri hrc hone
    have rr : ∀ r, r ∉ cntScr → x 1 r = σ 1 r := j5
    have r11 : x 1 11 = 1 := by rw [rr 11 (by decide), h11]
    have r12 : x 1 12 = 2 := by rw [rr 12 (by decide), h12]
    have r13 : x 1 13 = 3 := by rw [rr 13 (by decide), h13]
    have r44 : x 1 44 = 0 := by rw [rr 44 (by decide), h44]
    have r67 : x 1 67 = OF := by rw [rr 67 (by decide), h67]
    have r76 : x 1 76 = ZT := by rw [rr 76 (by decide), h76]
    have r91 : x 1 91 = ((2 ^ bl : ℕ) : ℤ) := by rw [rr 91 (by decide), h91]
    have r92 : x 1 92 = TC := by rw [rr 92 (by decide), h92]
    have r93 : x 1 93 = t0 := by rw [rr 93 (by decide), h93]
    have r94 : x 1 94 = tl := by rw [rr 94 (by decide), h94]
    have r95 : x 1 95 = b0 := by rw [rr 95 (by decide), h95]
    have r96 : x 1 96 = bl := by rw [rr 96 (by decide), h96]
    have r97 : x 1 97 = ((0 : ℕ) : ℤ) := by rw [rr 97 (by decide), h97]; simp
    have r90 : x 1 90 = k := by rw [hri]; simp
    have xZT : ∀ j, x ZT j = Zf j := fun j => by rw [j4 ZT j (by omega) (Ne.symm dOZ), hZf]
    have xTC : ∀ j, x TC j = σ TC j := fun j => j4 TC j (by omega) (Ne.symm dOT)
    have hVk : 3 ^ tl + 2 ^ bl + k + n + 0 + OF + ZT + TC + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V := by
      linarith only [hV, hk]
    have hd := Sem_hd (K := K) (Wb := Wb) (low := low) n t0 tl b0 bl k (tcf k) (k % 2 ^ bl) TC OF ZT 0
      V Zmax Zf x hdis hn1 hn2 hOF hOFK hZT hZTK hTC hTCK dOZ xZT hZ
      (by rw [xTC]; exact (hTCf k hk).1) (hTCf k hk).2 rfl hVW hVk r11 r12 r13 r44 r67 r76 r90 r91
      r92 r93 r94 r95 r96 r97
    refine Sem.seq' hd fun σ₂ hσ₂ => ?_
    obtain ⟨e68, e69, efr, eoth, ereg⟩ := hσ₂
    have sr : ∀ r, r ∉ hdScr → σ₂ 1 r = x 1 r := ereg
    have s21 : σ₂ 1 21 = sα := by rw [sr 21 (by decide), rr 21 (by decide), h21]
    have s22 : σ₂ 1 22 = c0 := by rw [sr 22 (by decide), rr 22 (by decide), h22]
    have s23 : σ₂ 1 23 = p := by rw [sr 23 (by decide), rr 23 (by decide), h23]
    have s26 : σ₂ 1 26 = q := by rw [sr 26 (by decide), rr 26 (by decide), h26]
    have s30 : σ₂ 1 30 = CF := by rw [sr 30 (by decide), rr 30 (by decide), h30]
    have s34 : σ₂ 1 34 = gw := by rw [sr 34 (by decide), rr 34 (by decide), h34]
    have s35 : σ₂ 1 35 = gm := by rw [sr 35 (by decide), rr 35 (by decide), h35]
    have s36 : σ₂ 1 36 = P := by rw [sr 36 (by decide), rr 36 (by decide), h36]
    have s37 : σ₂ 1 37 = P2m1 := by rw [sr 37 (by decide), rr 37 (by decide), h37]
    have s38 : σ₂ 1 38 = tw := by rw [sr 38 (by decide), rr 38 (by decide), h38]
    have s39 : σ₂ 1 39 = x 1 39 := sr 39 (by decide)
    have s11 : σ₂ 1 11 = 1 := by rw [sr 11 (by decide), r11]
    have s16 : σ₂ 1 16 = x 1 16 := sr 16 (by decide)
    have e68' : σ₂ 1 68 = hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) := e68
    have sC : ∀ b, σ₂ CF b = (blist Bf N1 b).length := fun b => by
      rw [eoth CF _ (by omega) (Ne.symm dOC), j4 CF _ (by omega) (Ne.symm dOC), hC]
    have hXk : (σ₂ 1 68 * σ₂ 1 21 + σ₂ 1 22) % σ₂ 1 23 = Xf k := by
      rw [e68', s21, s22, s23]; exact hXf k hk
    have hAk : (σ₂ 1 34 - σ₂ 1 69 * σ₂ 1 35) * σ₂ 1 36 + (σ₂ 1 36 - (Xf k : ℤ) / σ₂ 1 26) % σ₂ 1 36
        = Af k := by rw [s34, e69, s35, s36, s26]; exact hAf k hk
    have hBk : (σ₂ 1 34 - σ₂ 1 69 * σ₂ 1 35) * σ₂ 1 36 + (σ₂ 1 37 - (Xf k : ℤ) / σ₂ 1 26) % σ₂ 1 36
        = Bbf k := by rw [s34, e69, s35, s36, s37, s26]; exact hBf k hk
    obtain ⟨ireg, ifr, i39⟩ := cntOps_run (low := low) σ₂ CF s30 (by omega) (Xf k) hXk (Af k)
      (Bbf k) hAk hBk
    have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
    have hK := hKV k hk
    have np : (0 : ℤ) ≤ p := by first | exact Int.natCast_nonneg _ | positivity
    have nq : (0 : ℤ) ≤ q := by first | exact Int.natCast_nonneg _ | positivity
    have nP : (0 : ℤ) ≤ P := by first | exact Int.natCast_nonneg _ | positivity
    have nP2 : (0 : ℤ) ≤ P2m1 := by first | exact Int.natCast_nonneg _ | positivity
    have ntz : (0 : ℤ) ≤ tnz tl (tcf k) := by first | exact Int.natCast_nonneg _ | positivity
    have ngm : (0 : ℤ) ≤ gm := by first | exact Int.natCast_nonneg _ | positivity
    have ngw : (0 : ℤ) ≤ gw := by first | exact Int.natCast_nonneg _ | positivity
    have ntw : (0 : ℤ) ≤ tw := by first | exact Int.natCast_nonneg _ | positivity
    have ntg : (0 : ℤ) ≤ (tnz tl (tcf k) : ℤ) * gm := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have nX : (0 : ℤ) ≤ Xf k := by first | exact Int.natCast_nonneg _ | positivity
    have nA : (0 : ℤ) ≤ Af k := by first | exact Int.natCast_nonneg _ | positivity
    have nB : (0 : ℤ) ≤ Bbf k := by first | exact Int.natCast_nonneg _ | positivity
    have hab1 := abs_nonneg (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl))
    have hab2 := abs_nonneg sα
    have hab3 := abs_nonneg (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα)
    have hab4 := abs_add_le (hkey Zf t0 tl b0 bl (tcf k) (k % 2 ^ bl) * sα) c0
    have hab5 := abs_nonneg c0
    have hab6 := abs_nonneg ((gw : ℤ) - (tnz tl (tcf k) : ℤ) * gm)
    have hab7 := abs_nonneg (((gw : ℤ) - (tnz tl (tcf k) : ℤ) * gm) * P)
    push_cast at hK
    have hXq : (Xf k : ℤ) / q ≤ Xf k := Int.ediv_le_self _ nX
    have hXq0 : 0 ≤ (Xf k : ℤ) / q := Int.ediv_nonneg nX nq
    have hm1 : |((P : ℤ) - (Xf k : ℤ) / q) % P| ≤ V := by
      rcases Nat.eq_zero_or_pos P with h0 | h0
      · subst h0; simp only [Nat.cast_zero, Int.emod_zero, zero_sub, abs_neg, abs_of_nonneg hXq0]
        linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0]
      · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
        have := Int.emod_lt_of_pos ((P : ℤ) - (Xf k : ℤ) / q) (by omega : (0 : ℤ) < P); linarith only [this, hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0]
    have hm2 : |((P2m1 : ℤ) - (Xf k : ℤ) / q) % P| ≤ V := by
      rcases Nat.eq_zero_or_pos P with h0 | h0
      · subst h0; simp only [Nat.cast_zero, Int.emod_zero]
        rw [abs_le]; constructor <;> linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0]
      · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
        have := Int.emod_lt_of_pos ((P2m1 : ℤ) - (Xf k : ℤ) / q) (by omega : (0 : ℤ) < P); linarith only [this, hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0]
    have hsum := Finset.sum_le_card_nsmul (Finset.range k) cntf (N1 + N1 * tw) (fun j _ => hcf j)
    simp only [Finset.card_range, smul_eq_mul] at hsum
    have hsumV : ((∑ j ∈ Finset.range k, cntf j : ℕ) : ℤ) + N1 + N1 * tw ≤ V := by
      have : (∑ j ∈ Finset.range k, cntf j) + N1 + N1 * tw ≤ V :=
        calc (∑ j ∈ Finset.range k, cntf j) + N1 + N1 * tw
            = (∑ j ∈ Finset.range k, cntf j) + (N1 + N1 * tw) := by rw [Nat.add_assoc]
          _ ≤ k * (N1 + N1 * tw) + (N1 + N1 * tw) := Nat.add_le_add_right hsum _
          _ = (k + 1) * (N1 + N1 * tw) := by rw [Nat.succ_mul]
          _ ≤ (N2 + 1) * (N1 + N1 * tw) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hk.le)
          _ ≤ V := hcV
      exact_mod_cast this
    have hCA : (blist Bf N1 (Af k)).length ≤ N1 := blist_length_le _ _ _
    have hCB : (blist Bf N1 (Bbf k)).length ≤ N1 := blist_length_le _ _ _
    have hCBt : (blist Bf N1 (Bbf k)).length * tw ≤ N1 * tw := Nat.mul_le_mul_right _ hCB
    have hCAz : ((blist Bf N1 (Af k)).length : ℤ) ≤ N1 := by exact_mod_cast hCA
    have hCBz : ((blist Bf N1 (Bbf k)).length : ℤ) * tw ≤ N1 * tw := by exact_mod_cast hCBt
    have nCA := Nat.cast_nonneg (α := ℤ) (blist Bf N1 (Af k)).length
    have nCB : (0 : ℤ) ≤ ((blist Bf N1 (Bbf k)).length : ℤ) * tw := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have nsum := Nat.cast_nonneg (α := ℤ) (∑ j ∈ Finset.range k, cntf j)
    have nN1t : (0 : ℤ) ≤ (N1 : ℤ) * tw := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hCBz2 : ((blist Bf N1 (Bbf k)).length : ℤ) ≤ N1 := by exact_mod_cast hCB
    refine ⟨by simp [Op.regs, cntOps], cntOps_ok σ₂ CF s30 (by omega) hCFK (Xf k) hXk (Af k) (Bbf k)
      hAk hBk V hb
      (by rw [e68']; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [s21]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [e68', s21]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s22]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [e68', s21, s22]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s23, abs_of_nonneg np]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2] : (Xf k : ℤ) ≤ V))
      (by rw [s26, abs_of_nonneg nq]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [e69, abs_of_nonneg ntz]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s35, abs_of_nonneg ngm]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [e69, s35, abs_of_nonneg ntg]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s34, abs_of_nonneg ngw]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [s34, e69, s35]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s36, abs_of_nonneg nP]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [s34, e69, s35, s36]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s26, abs_of_nonneg hXq0]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s36, s26, abs_le]; constructor <;> linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [s36, s26]; exact hm1)
      (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2] : (Af k : ℤ) ≤ V))
      (by rw [s37, abs_of_nonneg nP2]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s37, s26, abs_le]; constructor <;> linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [s37, s36, s26]; exact hm2)
      (by exact_mod_cast (by push_cast; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2] : (Bbf k : ℤ) ≤ V)) (by omega)
      (by rw [sC, abs_of_nonneg nCA]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]) (by rw [s39, j1, abs_of_nonneg nsum]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s39, j1, sC, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [sC, abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [s38, abs_of_nonneg ntw]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2])
      (by rw [sC, s38, abs_of_nonneg nCB]; linarith only [hK, hab1, hab2, hab3, hab4, hab5, hab6, hab7, np, nq, nP, nP2, ntz, ngm, ngw, ntw, ntg, nX, nA, nB, hXq, hXq0, hsumV, hCAz, hCBz, nCA, nCB, nsum, nN1t, hCBz2]), ?_, by norm_num [cntOps]⟩
    have xr : ∀ r, r ∉ [20, 25, 27, 29, 31, 39, 40] → runOps low cntOps σ₂ 1 r = σ₂ 1 r := ireg
    refine ⟨⟨?_, fun t i ht a => ?_, fun r hr => ?_⟩, ?_, ?_, ?_⟩
    · rw [i39, s39, j1, sC, sC, s38, Finset.sum_range_succ]; simp only [cntf]; push_cast; ring
    · rw [ifr t i ht, eoth t i ht a, j4 t i ht a]
    · have h1 : r ∉ [20, 25, 27, 29, 31, 39, 40] := fun h =>
        hr ((by decide : ([20, 25, 27, 29, 31, 39, 40] : List ℕ) ⊆ cntScr) h)
      have h2 : r ∉ hdScr := fun h => hr ((by decide : hdScr ⊆ cntScr) h)
      rw [xr r h1, sr r h2, j5 r hr]
    · rw [xr 90 (by decide), sr 90 (by decide)]
    · rw [xr 16 (by decide), s16]
    · rw [xr 11 (by decide), s11]

end CNT

end VM
end SubsetSumPartialMatch.SubsetSum


