-- Prove2me | Definitions.hex_0c.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FH
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_FH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:31:39.570571+00:00
-- url     : https://prove2.me/theorems/0cf5f849-2d45-461e-af0a-38657c1d9b1d
-- title:
--   ENUM library FH: decoding the k-th element of a half list on the log-cost RAM
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13). The $k$-th element of a half list is the vector whose ternary part on $[t_0,t_0+t_\ell)$ is given by the $\lfloor k/2^{b_\ell}\rfloor$-th code of a table of ternary codes and whose binary part on $[b_0,b_0+b_\ell)$ is $k \bmod 2^{b_\ell}$. The library proves that its key $a\cdot z$ is the sum of the two window sums, and specifies a RAM routine that decodes this element into a frame, computing its key and its number of nonzero ternary entries.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_85.hex_33.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_D2F
import Definitions.hex_fe.hex_85.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FA
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def hv (t0 tl b0 bl tc bc j : ℕ) : ℤ :=
  if t0 ≤ j ∧ j < t0 + tl then val (dig 3 tc (j - t0))
  else if b0 ≤ j ∧ j < b0 + bl then val (dig 2 bc (j - b0)) else 0

def hdA : List Op := [.div 88 90 91, .mod 78 90 91, .rd 77 92 88, .set 60 3, .add 61 94 44,
  .set 62 0, .add 63 93 44, .add 64 77 44, .set 65 1, .add 66 97 44, .set 68 0, .set 69 0]

def hdB : List Op := [.set 60 2, .add 61 96 44, .set 62 0, .add 63 95 44, .add 64 78 44,
  .set 65 0]

def hdS : Stm := .seq (.ops hdA) (.seq dlS (.seq (.ops hdB) dlS))

def hdScr : List ℕ := [60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 88]

section HD
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem hdA_run (x : St) (h44 : x 1 44 = 0) (hTC : (x 1 92).toNat ≠ 1) :
    (runOps low hdA x) 1 88 = x 1 90 / x 1 91 ∧ (runOps low hdA x) 1 78 = x 1 90 % x 1 91 ∧
    (runOps low hdA x) 1 77 = x (x 1 92).toNat (x 1 90 / x 1 91).toNat ∧
    (runOps low hdA x) 1 60 = 3 ∧ (runOps low hdA x) 1 61 = x 1 94 ∧
    (runOps low hdA x) 1 62 = 0 ∧ (runOps low hdA x) 1 63 = x 1 93 ∧
    (runOps low hdA x) 1 64 = x (x 1 92).toNat (x 1 90 / x 1 91).toNat ∧
    (runOps low hdA x) 1 65 = 1 ∧ (runOps low hdA x) 1 66 = x 1 97 ∧
    (runOps low hdA x) 1 68 = 0 ∧ (runOps low hdA x) 1 69 = 0 ∧
    (∀ r, r ∉ [88, 78, 77, 60, 61, 62, 63, 64, 65, 66, 68, 69] → (runOps low hdA x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low hdA x) t i = x t i) := by
  have hTC' : ¬ ((x 1 92).toNat = 1) := hTC
  simp only [hdA, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h44, hTC']; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2]
  · simp [vupd_apply, ht]

theorem hdB_run (x : St) (h44 : x 1 44 = 0) :
    (runOps low hdB x) 1 60 = 2 ∧ (runOps low hdB x) 1 61 = x 1 96 ∧
    (runOps low hdB x) 1 62 = 0 ∧ (runOps low hdB x) 1 63 = x 1 95 ∧
    (runOps low hdB x) 1 64 = x 1 78 ∧ (runOps low hdB x) 1 65 = 0 ∧
    (∀ r, r ∉ [60, 61, 62, 63, 64, 65] → (runOps low hdB x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low hdB x) t i = x t i) := by
  simp only [hdB, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h44]; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
  · simp [vupd_apply, ht]

set_option maxHeartbeats 4000000 in
theorem Sem_hd (n t0 tl b0 bl k tc bc TC OF ZT off V Zmax : ℕ) (Zf : ℕ → ℤ) (σ : St)
    (hdis : t0 + tl ≤ b0 ∨ b0 + bl ≤ t0) (hn1 : t0 + tl ≤ n) (hn2 : b0 + bl ≤ n)
    (hOF : 2 ≤ OF) (hOFK : OF < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K) (hTC : 2 ≤ TC) (hTCK : TC < K)
    (hOFZ : OF ≠ ZT)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (htc : σ TC (k / 2 ^ bl) = tc) (htc3 : tc < 3 ^ tl) (hbc : k % 2 ^ bl = bc)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ tl + 2 ^ bl + k + n + off + OF + ZT + TC + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h67 : σ 1 67 = OF) (h76 : σ 1 76 = ZT) (h90 : σ 1 90 = k) (h91 : σ 1 91 = ((2 ^ bl : ℕ) : ℤ))
    (h92 : σ 1 92 = TC) (h93 : σ 1 93 = t0) (h94 : σ 1 94 = tl) (h95 : σ 1 95 = b0)
    (h96 : σ 1 96 = bl) (h97 : σ 1 97 = off) :
    Sem K Wb low hdS σ (fun y =>
      y 1 68 = (∑ j ∈ Finset.range tl, val (dig 3 tc j) * Zf (t0 + j)) +
        ∑ j ∈ Finset.range bl, val (dig 2 bc j) * Zf (b0 + j) ∧
      y 1 69 = (tnz tl tc : ℤ) ∧
      (∀ i, y OF i = if off + t0 ≤ i ∧ i < off + t0 + tl then val (dig 3 tc (i - (off + t0)))
        else if off + b0 ≤ i ∧ i < off + b0 + bl then val (dig 2 bc (i - (off + b0)))
        else σ OF i) ∧
      (∀ t i, t ≠ 1 → t ≠ OF → y t i = σ t i) ∧
      (∀ r, r ∉ hdScr → y 1 r = σ 1 r))
      (12 * U K Wb + (((tl : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((bl : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) := by
  have hU := U_nonneg (K := K) Wb
  have hW2 : 2 ≤ Wb := two_le_Wb hVW (by omega)
  have hp : 0 < 2 ^ bl := by positivity
  have hbcl : bc < 2 ^ bl := by rw [← hbc]; exact Nat.mod_lt _ hp
  have hci : k / 2 ^ bl ≤ k := Nat.div_le_self _ _

  obtain ⟨a88, a78, a77, a60, a61, a62, a63, a64, a65, a66, a68, a69, areg, afr⟩ :=
    hdA_run (low := low) σ h44 (by rw [h92]; simp; omega)
  have e88 : σ 1 90 / σ 1 91 = ((k / 2 ^ bl : ℕ) : ℤ) := by rw [h90, h91]; push_cast; rfl
  have e78 : σ 1 90 % σ 1 91 = (bc : ℤ) := by rw [h90, h91, ← hbc]; push_cast; rfl
  have e77 : σ (σ 1 92).toNat (σ 1 90 / σ 1 91).toNat = tc := by
    rw [e88, h92]; simp only [Int.toNat_natCast]; rw [htc]
  rw [e88] at a88; rw [e78] at a78; rw [e77] at a77 a64
  generalize hx1 : runOps low hdA σ = x1 at a88 a78 a77 a60 a61 a62 a63 a64 a65 a66 a68 a69 areg afr
  refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, hdA], ?_, hx1, by norm_num [hdA]⟩
    fun σ₁ hσ₁ => ?_
  · have hTC1 : TC ≠ 1 := by omega
    simp only [hdA, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [h90, h91, h92, h93, h94, h97, h44, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true,
      and_false, false_and, Int.toNat_natCast, hTC1]
    rw [show ((k : ℤ) / ((2 ^ bl : ℕ) : ℤ)) = ((k / 2 ^ bl : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast, htc]
    repeat' apply And.intro
    all_goals first
      | positivity
      | omega
      | (apply wlV hVW; rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : k / 2 ^ bl ≤ V))
      | (apply wlV hVW; rw [abs_le]; constructor <;> omega)
  rw [hσ₁]
  have x1r : ∀ r, r ∉ [88, 78, 77, 60, 61, 62, 63, 64, 65, 66, 68, 69] → x1 1 r = σ 1 r := areg
  have x1_11 : x1 1 11 = 1 := by rw [x1r 11 (by decide), h11]
  have x1_12 : x1 1 12 = 2 := by rw [x1r 12 (by decide), h12]
  have x1_13 : x1 1 13 = 3 := by rw [x1r 13 (by decide), h13]
  have x1_44 : x1 1 44 = 0 := by rw [x1r 44 (by decide), h44]
  have x1_67 : x1 1 67 = OF := by rw [x1r 67 (by decide), h67]
  have x1_76 : x1 1 76 = ZT := by rw [x1r 76 (by decide), h76]
  have hZ1 : ∀ i, |x1 ZT i| ≤ Zmax := fun i => by rw [afr ZT i (by omega), hZf]; exact hZ i
  have hdl1 := Sem_dl (K := K) (Wb := Wb) (low := low) 3 tc tl t0 1 off OF ZT V Zmax 0 0 x1
    (Or.inr rfl) le_rfl hOF hOFK hZTK hOFZ (by omega) hZ1 hVW
    (by simp only [abs_zero]; have h0 : tl * Zmax ≤ n * Zmax := Nat.mul_le_mul_right _ (by omega); have h1 : ((tc : ℕ) : ℤ) ≤ ((3 ^ tl : ℕ) : ℤ) := (by exact_mod_cast htc3.le); have h2 : ((3 ^ tl + 2 ^ bl + k + n + off + OF + ZT + TC + Zmax + 4 + 2 * (n * Zmax) + 2 * n : ℕ) : ℤ) ≤ V := (by exact_mod_cast hV); have h3 : ((tl * Zmax : ℕ) : ℤ) ≤ ((n * Zmax : ℕ) : ℤ) := (by exact_mod_cast h0); have h4 : ((t0 + tl : ℕ) : ℤ) ≤ n := (by exact_mod_cast hn1); have h5 : (0 : ℤ) ≤ 2 ^ bl := (by positivity); have h6 : (0 : ℤ) ≤ (n : ℤ) * Zmax := (by positivity); have h7 := Int.natCast_nonneg k; have h8 := Int.natCast_nonneg TC; have h9 := Int.natCast_nonneg t0; have h10 := Int.natCast_nonneg tl; push_cast at h1 h2 h3 h4 ⊢; linarith) a60 (by rw [a61, h94]) a62 x1_11 x1_12 x1_13
    (by rw [a63, h93]) a64 (by rw [a65]; simp) (by rw [a66, h97]) x1_67 x1_76 a68 a69
  refine Sem.seq' hdl1 fun σ₂ hσ₂ => ?_
  obtain ⟨d68, d69, d64, dfr, dreg⟩ := hσ₂
  have y44 : σ₂ 1 44 = 0 := by rw [dreg 44 (by decide), x1_44]
  obtain ⟨b60, b61, b62, b63, b64, b65, breg, bfr⟩ := hdB_run (low := low) σ₂ y44
  have y96 : σ₂ 1 96 = bl := by rw [dreg 96 (by decide), x1r 96 (by decide), h96]
  have y95 : σ₂ 1 95 = b0 := by rw [dreg 95 (by decide), x1r 95 (by decide), h95]
  have y78 : σ₂ 1 78 = bc := by rw [dreg 78 (by decide), a78]
  generalize hx3 : runOps low hdB σ₂ = x3 at b60 b61 b62 b63 b64 b65 breg bfr
  refine Sem.seq' (R₁ := fun y => y = x3) ⟨by simp [Op.regs, hdB], ?_, hx3, by norm_num [hdB]⟩
    fun σ₃ hσ₃ => ?_
  · simp only [hdB, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [y96, y95, y78, y44, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | omega
      | (apply wlV hVW; rw [abs_le]; constructor <;> omega)
  rw [hσ₃]
  have x3r : ∀ r, r ∉ [60, 61, 62, 63, 64, 65] → x3 1 r = σ₂ 1 r := breg
  have z1 : ∀ j, x1 ZT j = Zf j := fun j => by rw [afr ZT j (by omega), hZf]
  have z2 : ∀ j, σ₂ ZT j = Zf j := fun j => by
    rw [dfr ZT j (by omega), if_neg (fun h => hOFZ h.1.symm), z1]
  have hZ3 : ∀ i, |x3 ZT i| ≤ Zmax := fun i => by rw [bfr ZT i (by omega), z2]; exact hZ i
  have hk1 := key_abs_bound 3 tc tl t0 Zf Zmax (by norm_num) le_rfl hZ 0
  have hn1' := nnz_abs_bound 3 tc tl 1 (by norm_num) le_rfl le_rfl 0
  have e68 : x3 1 68 = 0 + ∑ j ∈ Finset.range tl, val (dig 3 tc j) * Zf (t0 + j) := by
    rw [x3r 68 (by decide), d68]; simp only [z1]
  have e69 : x3 1 69 = 0 + ((1 : ℕ) : ℤ) * ∑ j ∈ Finset.range tl, (nzd (dig 3 tc j) : ℤ) := by
    rw [x3r 69 (by decide), d69]
  have hdl2 := Sem_dl (K := K) (Wb := Wb) (low := low) 2 bc bl b0 0 off OF ZT V Zmax _ _ x3
    (Or.inl rfl) (by norm_num) hOF hOFK hZTK hOFZ (by omega) hZ3 hVW
    (by
      have m1 : tl * Zmax ≤ n * Zmax := Nat.mul_le_mul_right _ (by omega)
      have m2 : bl * Zmax ≤ n * Zmax := Nat.mul_le_mul_right _ (by omega)
      have hbig : bc + b0 + bl + off + OF + ZT + Zmax + 4 + tl * Zmax + tl + bl * Zmax + bl ≤ V := by
        omega
      have := (Nat.cast_le (α := ℤ)).mpr hbig
      push_cast at this
      simp only [abs_zero, zero_add] at hk1 hn1' ⊢
      push_cast at hn1' ⊢
      linarith) b60
    (by rw [b61, y96]) b62
    (by rw [x3r 11 (by decide), dreg 11 (by decide), x1_11])
    (by rw [x3r 12 (by decide), dreg 12 (by decide), x1_12])
    (by rw [x3r 13 (by decide), dreg 13 (by decide), x1_13])
    (by rw [b63, y95]) (by rw [b64, y78]) (by rw [b65]; simp)
    (by rw [x3r 66 (by decide), dreg 66 (by decide), a66, h97])
    (by rw [x3r 67 (by decide), dreg 67 (by decide), x1_67])
    (by rw [x3r 76 (by decide), dreg 76 (by decide), x1_76]) e68 e69
  refine Sem.post_mono hdl2 fun y hy => ?_
  obtain ⟨f68, f69, f64, ffr, freg⟩ := hy
  have z3 : ∀ j, x3 ZT j = Zf j := fun j => by rw [bfr ZT j (by omega), z2]
  refine ⟨?_, ?_, fun i => ?_, fun t i ht h2 => ?_, fun r hr => ?_⟩
  · rw [f68]; simp only [z3, zero_add]
  · rw [f69, tnz]; push_cast; ring
  · rw [ffr OF i (by omega), bfr OF i (by omega), dfr OF i (by omega), afr OF i (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ffr t i ht, if_neg (fun h => h2 h.1), bfr t i ht, dfr t i ht, if_neg (fun h => h2 h.1),
      afr t i ht]
  · have h1 : r ∉ dlScr := fun h => hr ((by decide : (dlScr : List ℕ) ⊆ hdScr) h)
    rw [freg r h1, x3r r (fun h => hr (by
      clear * - h; revert h; simp only [hdScr, List.mem_cons, List.not_mem_nil, or_false]; omega)),
      dreg r h1, x1r r (fun h => hr (by
      clear * - h; revert h; simp only [hdScr, List.mem_cons, List.not_mem_nil, or_false]; omega))]

end HD

end VM
end SubsetSumPartialMatch.SubsetSum


