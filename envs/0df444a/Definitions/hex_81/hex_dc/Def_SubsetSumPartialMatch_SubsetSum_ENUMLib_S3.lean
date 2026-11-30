-- Prove2me | Definitions.hex_81.hex_dc.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S3
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_S3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:47:39.700934+00:00
-- url     : https://prove2.me/theorems/81dc244f-f6e3-48ed-a378-ac2b902a12aa
-- title:
--   ENUM library S3: the collection pass, part 3 (entry step)
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Specification and cost of the entry step of the collection pass: it reads the next index $k_1$ of the current bucket and, when $(x_1+x_2)\bmod p<q$, emits the record of the pair $(k_1,k_2)$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_8a.hex_ca.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_R
import Definitions.hex_c0.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_S
set_option maxHeartbeats 1000000
namespace SubsetSumPartialMatch.SubsetSum
namespace VM
section COL
variable {K Wb : ℕ} {low : ℕ → ℤ}

def addIf (s : Bool) (ps : List (ℕ × ℕ)) (pr : ℕ × ℕ) : List (ℕ × ℕ) :=
  ps ++ (if s then [pr] else [])

set_option maxHeartbeats 8000000 in
theorem Sem_ent (n t1 l1 c1 d1 t2 l2 c2 d2 TC1 TC2 RF ZT V Zmax X1F GF N1 b j k2 m x2 p q : ℕ)
    (Zf : ℕ → ℤ) (tcf1 tcf2 X1f : ℕ → ℕ) (lst : List ℕ) (ps : List (ℕ × ℕ))
    (E : ℕ → ℕ → ℕ → ℤ) (x : St)
    (hdis1 : t1 + l1 ≤ c1 ∨ c1 + d1 ≤ t1) (hn11 : t1 + l1 ≤ n) (hn12 : c1 + d1 ≤ n)
    (hdis2 : t2 + l2 ≤ c2 ∨ c2 + d2 ≤ t2) (hn21 : t2 + l2 ≤ n) (hn22 : c2 + d2 ≤ n)
    (hdj : ∀ j, (t1 ≤ j ∧ j < t1 + l1 ∨ c1 ≤ j ∧ j < c1 + d1) →
      ¬ (t2 ≤ j ∧ j < t2 + l2 ∨ c2 ≤ j ∧ j < c2 + d2))
    (hE : ∀ k1 j, E k1 k2 j = hv t1 l1 c1 d1 (tcf1 k1) (k1 % 2 ^ d1) j +
      hv t2 l2 c2 d2 (tcf2 k2) (k2 % 2 ^ d2) j) (hn0 : 0 < n)
    (hRF : 2 ≤ RF) (hRFK : RF < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K) (hT1 : 2 ≤ TC1) (hT1K : TC1 < K)
    (hT2 : 2 ≤ TC2) (hT2K : TC2 < K) (hX1 : 2 ≤ X1F) (hX1K : X1F < K) (hG : 2 ≤ GF) (hGK : GF < K)
    (dRZ : RF ≠ ZT) (dR2 : RF ≠ TC2)
    (hZf : ∀ j, x ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (hj : j < lst.length) (hlst : ∀ k ∈ lst, k < N1)
    (hGv : x GF (b * N1 + j) = lst.getD j 0)
    (hX1f : ∀ k < N1, x X1F k = X1f k) (hX1p : ∀ k < N1, X1f k < p)
    (htc1 : ∀ k < N1, x TC1 (k / 2 ^ d1) = tcf1 k ∧ tcf1 k < 3 ^ l1)
    (htc2 : x TC2 (k2 / 2 ^ d2) = tcf2 k2) (htc23 : tcf2 k2 < 3 ^ l2)
    (hR : ∀ i, x RF i = recF n E ps i)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV1 : 3 ^ l1 + 2 ^ d1 + N1 + n + ps.length * n + RF + ZT + TC1 + Zmax + 4 + 2 * (n * Zmax) +
      2 * n ≤ V)
    (hV2 : 3 ^ l2 + 2 ^ d2 + k2 + n + ps.length * n + RF + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) +
      2 * n ≤ V)
    (hV3 : ps.length + 1 + t1 + l1 + c1 + d1 + t2 + l2 + c2 + d2 ≤ V)
    (hV4 : b + b * N1 + j + 2 * p + q + m + 2 + X1F + GF ≤ V) (hx2 : x2 < p)
    (h11 : x 1 11 = 1) (h12 : x 1 12 = 2) (h13 : x 1 13 = 3) (h44 : x 1 44 = 0) (h76 : x 1 76 = ZT)
    (h52 : x 1 52 = ((2 ^ d1 : ℕ) : ℤ)) (h53 : x 1 53 = TC1) (h54 : x 1 54 = t1) (h55 : x 1 55 = l1)
    (h56 : x 1 56 = c1) (h57 : x 1 57 = d1) (h58 : x 1 58 = ((2 ^ d2 : ℕ) : ℤ))
    (h59 : x 1 59 = TC2) (h84 : x 1 84 = t2) (h85 : x 1 85 = l2) (h86 : x 1 86 = c2)
    (h87 : x 1 87 = d2) (h80 : x 1 80 = k2) (h42 : x 1 42 = ps.length) (h47 : x 1 47 = n)
    (h50 : x 1 50 = RF) (h18 : x 1 18 = b) (h82 : x 1 82 = j) (h83 : x 1 83 = m)
    (h32 : x 1 32 = N1) (h33 : x 1 33 = GF) (h24 : x 1 24 = X1F) (h17 : x 1 17 = x2)
    (h23 : x 1 23 = p) (h26 : x 1 26 = q) :
    Sem K Wb low entS x (fun y =>
      y 1 82 = ((j + 1 : ℕ) : ℤ) ∧ y 1 83 = (m : ℤ) - 1 ∧
      y 1 42 = (addIf (decide ((X1f (lst.getD j 0) + x2) % p < q)) ps (lst.getD j 0, k2)).length ∧
      (∀ i, y RF i = recF n E
        (addIf (decide ((X1f (lst.getD j 0) + x2) % p < q)) ps (lst.getD j 0, k2)) i) ∧
      (∀ t i, t ≠ 1 → t ≠ RF → y t i = x t i) ∧
      (∀ r, r ∉ entScr → y 1 r = x 1 r))
      (9 * U K Wb + (U K Wb + (9 * U K Wb + ((12 * U K Wb + (((l1 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d1 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) +
        (7 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 1 * U K Wb)))))) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  set k1 := lst.getD j 0 with hk1
  have hk1N : k1 < N1 := hlst k1 (by rw [hk1, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
  have hXk := hX1p k1 hk1N
  obtain ⟨ereg, efr, e89, e20, e82, e83⟩ := entOps_run (low := low) x X1F GF h24 h33 (by omega)
    (by omega) b j N1 k1 h18 h82 h32 hGv
  generalize hx1 : runOps low entOps x = x1 at ereg efr e89 e20 e82 e83
  have hbN : b * N1 + j ≤ V := by omega
  refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, entOps], ?_, hx1, by norm_num [entOps]⟩
    fun σ₁ hσ₁ => ?_
  · have hk' : x GF ((((b * N1 + j : ℕ) : ℤ)).toNat) = k1 := by rw [Int.toNat_natCast]; exact hGv
    have a1 : (1 : ℕ) ≠ X1F := by omega
    have a3 : (1 : ℕ) ≠ GF := by omega
    have a1' : X1F ≠ 1 := by omega
    have a3' : GF ≠ 1 := by omega
    simp only [entOps, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [h18, h32, h82, h33, h24, h17, h23, h26, h83, h11, a1, a3, a1', a3', Nat.reduceEqDiff,
      ↓reduceIte, true_and, and_true, false_and, and_false]
    simp only [show (b : ℤ) * N1 + j = ((b * N1 + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      hGv, ← hk1, hX1f k1 hk1N, a1', a3', a1, a3, false_and, and_false, ↓reduceIte]
    try simp only [hGv, ← hk1, hX1f k1 hk1N, Int.toNat_natCast]
    have hmod := Int.emod_nonneg ((X1f k1 : ℤ) + x2) (by omega : (p : ℤ) ≠ 0)
    have hmod2 := Int.emod_lt_of_pos ((X1f k1 : ℤ) + x2) (by omega : (0 : ℤ) < p)
    have hV4z : ((b + b * N1 + j + 2 * p + q + m + 2 + X1F + GF : ℕ) : ℤ) ≤ V := by exact_mod_cast hV4
    have hV1z : ((N1 + n : ℕ) : ℤ) ≤ V := by
      exact_mod_cast (show N1 + n ≤ V by generalize 3 ^ l1 = A at hV1; generalize 2 ^ d1 = B at hV1; omega)
    push_cast at hV4z hV1z
    have z1 : (0 : ℤ) ≤ (b : ℤ) * N1 := by positivity
    repeat' apply And.intro
    all_goals first
      | omega
      | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
      | (apply hb; rw [abs_of_nonneg (by first | exact Int.natCast_nonneg _ | positivity)]; push_cast; linarith)
  rw [hσ₁]
  have r20 : x1 1 20 = (q : ℤ) - ((X1f k1 : ℤ) + x2) % p := by
    rw [e20, hX1f k1 hk1N, h26, h17, h23]
  have xr : ∀ r, r ∉ [40, 89, 20, 82, 83] → x1 1 r = x 1 r := ereg
  refine ⟨by norm_num, ?_, fun hpos => ?_, fun hneg => ?_⟩
  · rw [r20]; apply hb
    have hmod := Int.emod_nonneg ((X1f k1 : ℤ) + x2) (by omega : (p : ℤ) ≠ 0)
    have hmod2 := Int.emod_lt_of_pos ((X1f k1 : ℤ) + x2) (by omega : (0 : ℤ) < p)
    rw [abs_le]; constructor <;> omega
  ·
    have hs : decide ((X1f k1 + x2) % p < q) = true := by
      rw [r20] at hpos; simp only [decide_eq_true_eq]; zify; omega
    have hem := Sem_emit (K := K) (Wb := Wb) (low := low) n t1 l1 c1 d1 t2 l2 c2 d2 k1 k2 (tcf1 k1)
      (k1 % 2 ^ d1) (tcf2 k2) (k2 % 2 ^ d2) TC1 TC2 RF ZT ps.length V Zmax Zf x1 hdis1 hn11 hn12
      hdis2 hn21 hn22 hRF hRFK hZT hZTK hT1 hT1K hT2 hT2K dRZ dR2
      (fun j => by rw [efr ZT j (by omega), hZf]) hZ
      (by rw [efr TC1 _ (by omega)]; exact (htc1 k1 hk1N).1) (htc1 k1 hk1N).2 rfl
      (by rw [efr TC2 _ (by omega)]; exact htc2) htc23 rfl hVW (by omega) hV2 hV3
      (by rw [xr 11 (by decide), h11]) (by rw [xr 12 (by decide), h12])
      (by rw [xr 13 (by decide), h13]) (by rw [xr 44 (by decide), h44])
      (by rw [xr 76 (by decide), h76]) (by rw [xr 52 (by decide), h52])
      (by rw [xr 53 (by decide), h53]) (by rw [xr 54 (by decide), h54])
      (by rw [xr 55 (by decide), h55]) (by rw [xr 56 (by decide), h56])
      (by rw [xr 57 (by decide), h57]) (by rw [xr 58 (by decide), h58])
      (by rw [xr 59 (by decide), h59]) (by rw [xr 84 (by decide), h84])
      (by rw [xr 85 (by decide), h85]) (by rw [xr 86 (by decide), h86])
      (by rw [xr 87 (by decide), h87]) e89 (by rw [xr 80 (by decide), h80])
      (by rw [xr 42 (by decide), h42]) (by rw [xr 47 (by decide), h47])
      (by rw [xr 50 (by decide), h50])
    refine Sem.mono _ _ _ _ _ _ hem ?_ (by linarith)
    rintro y ⟨y42, yRF, yoth, yreg⟩
    have n82 : (82 : ℕ) ∉ emScr := by decide
    have n83 : (83 : ℕ) ∉ emScr := by decide
    refine ⟨by rw [yreg 82 n82, e82, h82, h11]; push_cast; ring,
      by rw [yreg 83 n83, e83, h83, h11], ?_, fun i => ?_, fun t i ht h2 => ?_, fun r hr => ?_⟩
    · rw [y42, hs]; simp [addIf]
    · rw [yRF i, hs]
      have hrec : ∀ i, x1 RF i = recF n E ps i := fun i => by rw [efr RF i (by omega), hR]
      have : (fun i => x1 RF i) = recF n E ps := funext hrec
      rw [show x1 RF = recF n E ps from this]
      exact recF_emit n t1 l1 c1 d1 t2 l2 c2 d2 (tcf1 k1) (k1 % 2 ^ d1) (tcf2 k2) (k2 % 2 ^ d2) k1 k2
        E ps hn0 hn11 hn12 hn21 hn22 hdj (hE k1) i
    · rw [yoth t i ht h2, efr t i ht]
    · have h1 : r ∉ emScr := fun h => hr ((by decide : emScr ⊆ entScr) h)
      have h2 : r ∉ [40, 89, 20, 82, 83] := fun h => hr ((by decide : ([40, 89, 20, 82, 83] : List ℕ) ⊆ entScr) h)
      rw [yreg r h1, xr r h2]
  · have hs : decide ((X1f k1 + x2) % p < q) = false := by
      rw [r20] at hneg; simp only [decide_eq_false_iff_not, not_lt]; zify; omega
    refine ⟨by simp, trivial, ?_, by simp; clear * - hU; positivity⟩
    simp only [runOps]
    refine ⟨by rw [e82, h82, h11]; push_cast; ring, by rw [e83, h83, h11], ?_, fun i => ?_,
      fun t i ht _ => efr t i ht, fun r hr => ?_⟩
    · rw [xr 42 (by decide), h42, hs]; simp [addIf]
    · rw [efr RF i (by omega), hR, hs]; simp [addIf]
    · have h2 : r ∉ [40, 89, 20, 82, 83] := fun h => hr ((by decide : ([40, 89, 20, 82, 83] : List ℕ) ⊆ entScr) h)
      exact xr r h2

end COL
end VM
end SubsetSumPartialMatch.SubsetSum


