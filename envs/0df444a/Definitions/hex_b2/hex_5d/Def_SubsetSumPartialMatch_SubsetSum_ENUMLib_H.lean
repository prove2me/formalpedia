-- Prove2me | Definitions.hex_b2.hex_5d.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_H
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_H
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:32.312478+00:00
-- url     : https://prove2.me/theorems/b25d4abb-1585-556d-b338-e67c0c21b343
-- title:
--   ENUM library H: emitting one output record
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source. It specifies a RAM routine that, given indices $k_1$ and $k_2$ of the two half lists, decodes both elements and writes the record $v_1+v_2$ into its own region of the output frame.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_0c.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FH
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def wput (off t0 tl b0 bl tc bc : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  if off + t0 ≤ i ∧ i < off + t0 + tl then val (dig 3 tc (i - (off + t0)))
  else if off + b0 ≤ i ∧ i < off + b0 + bl then val (dig 2 bc (i - (off + b0))) else f i

def setL1 : List Op := [.add 91 52 44, .add 92 53 44, .add 93 54 44, .add 94 55 44, .add 95 56 44,
  .add 96 57 44, .add 90 89 44, .mul 97 42 47, .add 67 50 44]

def setL2 : List Op := [.add 91 58 44, .add 92 59 44, .add 93 84 44, .add 94 85 44, .add 95 86 44,
  .add 96 87 44, .add 90 80 44]

def emitS : Stm := .seq (.ops setL1) (.seq hdS (.seq (.ops setL2) (.seq hdS (.ops [.add 42 42 11]))))

def emScr : List ℕ := [42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 88,
  90, 91, 92, 93, 94, 95, 96, 97]

section EM
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem setL1_run (x : St) (h44 : x 1 44 = 0) :
    (runOps low setL1 x) 1 91 = x 1 52 ∧ (runOps low setL1 x) 1 92 = x 1 53 ∧
    (runOps low setL1 x) 1 93 = x 1 54 ∧ (runOps low setL1 x) 1 94 = x 1 55 ∧
    (runOps low setL1 x) 1 95 = x 1 56 ∧ (runOps low setL1 x) 1 96 = x 1 57 ∧
    (runOps low setL1 x) 1 90 = x 1 89 ∧ (runOps low setL1 x) 1 97 = x 1 42 * x 1 47 ∧
    (runOps low setL1 x) 1 67 = x 1 50 ∧
    (∀ r, r ∉ [91, 92, 93, 94, 95, 96, 90, 97, 67] → (runOps low setL1 x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low setL1 x) t i = x t i) := by
  simp only [setL1, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h44]; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2]
  · simp [vupd_apply, ht]

theorem setL2_run (x : St) (h44 : x 1 44 = 0) :
    (runOps low setL2 x) 1 91 = x 1 58 ∧ (runOps low setL2 x) 1 92 = x 1 59 ∧
    (runOps low setL2 x) 1 93 = x 1 84 ∧ (runOps low setL2 x) 1 94 = x 1 85 ∧
    (runOps low setL2 x) 1 95 = x 1 86 ∧ (runOps low setL2 x) 1 96 = x 1 87 ∧
    (runOps low setL2 x) 1 90 = x 1 80 ∧
    (∀ r, r ∉ [91, 92, 93, 94, 95, 96, 90] → (runOps low setL2 x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low setL2 x) t i = x t i) := by
  simp only [setL2, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h44]; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2]
  · simp [vupd_apply, ht]

set_option maxHeartbeats 8000000 in
theorem Sem_emit (n t1 l1 c1 d1 t2 l2 c2 d2 k1 k2 tc1 bc1 tc2 bc2 TC1 TC2 OUT ZT r V Zmax : ℕ)
    (Zf : ℕ → ℤ) (σ : St)
    (hdis1 : t1 + l1 ≤ c1 ∨ c1 + d1 ≤ t1) (hn11 : t1 + l1 ≤ n) (hn12 : c1 + d1 ≤ n)
    (hdis2 : t2 + l2 ≤ c2 ∨ c2 + d2 ≤ t2) (hn21 : t2 + l2 ≤ n) (hn22 : c2 + d2 ≤ n)
    (hOU : 2 ≤ OUT) (hOUK : OUT < K) (hZT : 2 ≤ ZT) (hZTK : ZT < K) (hT1 : 2 ≤ TC1)
    (hT1K : TC1 < K) (hT2 : 2 ≤ TC2) (hT2K : TC2 < K) (dOZ : OUT ≠ ZT) (dO2 : OUT ≠ TC2)
    (hZf : ∀ j, σ ZT j = Zf j) (hZ : ∀ j, |Zf j| ≤ Zmax)
    (htc1 : σ TC1 (k1 / 2 ^ d1) = tc1) (htc13 : tc1 < 3 ^ l1) (hbc1 : k1 % 2 ^ d1 = bc1)
    (htc2 : σ TC2 (k2 / 2 ^ d2) = tc2) (htc23 : tc2 < 3 ^ l2) (hbc2 : k2 % 2 ^ d2 = bc2)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV1 : 3 ^ l1 + 2 ^ d1 + k1 + n + r * n + OUT + ZT + TC1 + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V)
    (hV2 : 3 ^ l2 + 2 ^ d2 + k2 + n + r * n + OUT + ZT + TC2 + Zmax + 4 + 2 * (n * Zmax) + 2 * n ≤ V)
    (hV3 : r + 1 + t1 + l1 + c1 + d1 + t2 + l2 + c2 + d2 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0) (h76 : σ 1 76 = ZT)
    (h52 : σ 1 52 = ((2 ^ d1 : ℕ) : ℤ)) (h53 : σ 1 53 = TC1) (h54 : σ 1 54 = t1) (h55 : σ 1 55 = l1)
    (h56 : σ 1 56 = c1) (h57 : σ 1 57 = d1) (h58 : σ 1 58 = ((2 ^ d2 : ℕ) : ℤ))
    (h59 : σ 1 59 = TC2) (h84 : σ 1 84 = t2) (h85 : σ 1 85 = l2) (h86 : σ 1 86 = c2)
    (h87 : σ 1 87 = d2) (h89 : σ 1 89 = k1) (h80 : σ 1 80 = k2) (h42 : σ 1 42 = r)
    (h47 : σ 1 47 = n) (h50 : σ 1 50 = OUT) :
    Sem K Wb low emitS σ (fun y =>
      y 1 42 = r + 1 ∧
      (∀ i, y OUT i = wput (r * n) t2 l2 c2 d2 tc2 bc2 (wput (r * n) t1 l1 c1 d1 tc1 bc1 (σ OUT)) i) ∧
      (∀ t i, t ≠ 1 → t ≠ OUT → y t i = σ t i) ∧
      (∀ r', r' ∉ emScr → y 1 r' = σ 1 r'))
      (9 * U K Wb + ((12 * U K Wb + (((l1 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d1 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) +
        (7 * U K Wb + ((12 * U K Wb + (((l2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb) +
        (6 * U K Wb + ((d2 : ℝ) + 1) * (15 * U K Wb + 3 * U K Wb)))) + 1 * U K Wb)))) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hrn : r * n ≤ V := by omega
  obtain ⟨a91, a92, a93, a94, a95, a96, a90, a97, a67, areg, afr⟩ := setL1_run (low := low) σ h44
  generalize hx1 : runOps low setL1 σ = x1 at a91 a92 a93 a94 a95 a96 a90 a97 a67 areg afr
  refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, setL1], ?_, hx1, by norm_num [setL1]⟩
    fun σ₁ hσ₁ => ?_
  · simp only [setL1, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [h52, h53, h54, h55, h56, h57, h89, h42, h47, h44, Nat.reduceEqDiff, ↓reduceIte,
      true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
      | (apply hb; rw [abs_of_nonneg (by positivity)]; push_cast; exact_mod_cast hrn)
      | (apply hb; rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show 2 ^ d1 ≤ V by omega))
  rw [hσ₁]
  have xr1 : ∀ r', r' ∉ [91, 92, 93, 94, 95, 96, 90, 97, 67] → x1 1 r' = σ 1 r' := areg
  have hd1 := Sem_hd (K := K) (Wb := Wb) (low := low) n t1 l1 c1 d1 k1 tc1 bc1 TC1 OUT ZT (r * n) V
    Zmax Zf x1 hdis1 hn11 hn12 hOU hOUK hZT hZTK hT1 hT1K dOZ
    (fun j => by rw [afr ZT j (by omega), hZf]) hZ (by rw [afr TC1 _ (by omega), htc1]) htc13 hbc1 hVW
    (by omega) (by rw [xr1 11 (by decide), h11]) (by rw [xr1 12 (by decide), h12])
    (by rw [xr1 13 (by decide), h13]) (by rw [xr1 44 (by decide), h44]) (by rw [a67, h50])
    (by rw [xr1 76 (by decide), h76]) (by rw [a90, h89]) (by rw [a91, h52]) (by rw [a92, h53])
    (by rw [a93, h54]) (by rw [a94, h55]) (by rw [a95, h56]) (by rw [a96, h57])
    (by rw [a97, h42, h47]; push_cast; ring)
  refine Sem.seq' hd1 fun σ₂ hσ₂ => ?_
  obtain ⟨-, -, efr, eoth, ereg⟩ := hσ₂
  have sr : ∀ r', r' ∉ hdScr → σ₂ 1 r' = x1 1 r' := ereg
  have s44 : σ₂ 1 44 = 0 := by rw [sr 44 (by decide), xr1 44 (by decide), h44]
  obtain ⟨b91, b92, b93, b94, b95, b96, b90, breg, bfr⟩ := setL2_run (low := low) σ₂ s44
  generalize hx3 : runOps low setL2 σ₂ = x3 at b91 b92 b93 b94 b95 b96 b90 breg bfr
  have sv : ∀ r', r' ∉ hdScr → r' ∉ [91, 92, 93, 94, 95, 96, 90, 97, 67] → σ₂ 1 r' = σ 1 r' :=
    fun r' h1 h2 => by rw [sr r' h1, xr1 r' h2]
  refine Sem.seq' (R₁ := fun y => y = x3) ⟨by simp [Op.regs, setL2], ?_, hx3, by norm_num [setL2]⟩
    fun σ₃ hσ₃ => ?_
  · simp only [setL2, okOps, Op.ok, Op.sem, vupd_apply]
    simp only [sv 58 (by decide) (by decide), sv 59 (by decide) (by decide),
      sv 84 (by decide) (by decide), sv 85 (by decide) (by decide), sv 86 (by decide) (by decide),
      sv 87 (by decide) (by decide), sv 80 (by decide) (by decide), s44, h58, h59, h84, h85, h86,
      h87, h80, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
      | (apply hb; rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show 2 ^ d2 ≤ V by omega))
  rw [hσ₃]
  have xr3 : ∀ r', r' ∉ [91, 92, 93, 94, 95, 96, 90] → x3 1 r' = σ₂ 1 r' := breg
  have w : ∀ r', r' ∉ [91, 92, 93, 94, 95, 96, 90] → r' ∉ hdScr →
      r' ∉ [91, 92, 93, 94, 95, 96, 90, 97, 67] → x3 1 r' = σ 1 r' := fun r' a b c => by
    rw [xr3 r' a, sv r' b c]
  have z3 : ∀ j, x3 ZT j = Zf j := fun j => by
    rw [bfr ZT j (by omega), eoth ZT j (by omega) (Ne.symm dOZ), afr ZT j (by omega), hZf]
  have hd2 := Sem_hd (K := K) (Wb := Wb) (low := low) n t2 l2 c2 d2 k2 tc2 bc2 TC2 OUT ZT (r * n) V
    Zmax Zf x3 hdis2 hn21 hn22 hOU hOUK hZT hZTK hT2 hT2K dOZ z3 hZ
    (by rw [bfr TC2 _ (by omega), eoth TC2 _ (by omega) (Ne.symm dO2), afr TC2 _ (by omega), htc2])
    htc23 hbc2 hVW (by omega)
    (by rw [w 11 (by decide) (by decide) (by decide), h11])
    (by rw [w 12 (by decide) (by decide) (by decide), h12])
    (by rw [w 13 (by decide) (by decide) (by decide), h13])
    (by rw [w 44 (by decide) (by decide) (by decide), h44])
    (by rw [xr3 67 (by decide), sr 67 (by decide), a67, h50])
    (by rw [w 76 (by decide) (by decide) (by decide), h76]) (by rw [b90, sv 80 (by decide) (by decide), h80])
    (by rw [b91, sv 58 (by decide) (by decide), h58]) (by rw [b92, sv 59 (by decide) (by decide), h59]) (by rw [b93, sv 84 (by decide) (by decide), h84]) (by rw [b94, sv 85 (by decide) (by decide), h85]) (by rw [b95, sv 86 (by decide) (by decide), h86])
    (by rw [b96, sv 87 (by decide) (by decide), h87]) (by rw [xr3 97 (by decide), sr 97 (by decide), a97, h42, h47]; push_cast; ring)
  refine Sem.seq' hd2 fun σ₄ hσ₄ => ?_
  obtain ⟨-, -, ffr, foth, freg⟩ := hσ₄
  have s42 : σ₄ 1 42 = r := by
    rw [freg 42 (by decide), xr3 42 (by decide), sr 42 (by decide), xr1 42 (by decide), h42]
  have s11 : σ₄ 1 11 = 1 := by
    rw [freg 11 (by decide), w 11 (by decide) (by decide) (by decide), h11]
  refine ⟨by simp [Op.regs], ?_, ?_, by norm_num⟩
  · simp only [okOps, Op.ok, s42, s11]
    exact ⟨⟨hb _ (by rw [abs_le]; constructor <;> omega), hb _ (by rw [abs_le]; constructor <;> omega)⟩,
      trivial⟩
  refine ⟨?_, fun i => ?_, fun t i ht h2 => ?_, fun r' hr' => ?_⟩
  · simp only [runOps, Op.sem, vupd_apply, s42, s11]; simp
  · simp only [runOps, Op.sem]
    rw [vupd_ne_t _ _ _ _ _ _ (by omega), ffr i, wput, wput]
    rw [bfr OUT _ (by omega), efr, afr OUT _ (by omega)]
  · simp only [runOps, Op.sem]
    rw [vupd_ne_t _ _ _ _ _ _ ht, foth t i ht h2, bfr t i ht, eoth t i ht h2, afr t i ht]
  · simp only [runOps, Op.sem]
    have h42 : r' ≠ 42 := fun h => hr' (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ h42]
    have e1 : r' ∉ hdScr := fun h => hr' ((by decide : (hdScr : List ℕ) ⊆ emScr) h)
    have e2 : r' ∉ [91, 92, 93, 94, 95, 96, 90] := fun h => hr' ((by decide : ([91, 92, 93, 94, 95, 96, 90] : List ℕ) ⊆ emScr) h)
    have e3 : r' ∉ [91, 92, 93, 94, 95, 96, 90, 97, 67] := fun h => hr' ((by decide : ([91, 92, 93, 94, 95, 96, 90, 97, 67] : List ℕ) ⊆ emScr) h)
    rw [freg r' e1, w r' e2 e1 e3]

end EM

end VM
end SubsetSumPartialMatch.SubsetSum


