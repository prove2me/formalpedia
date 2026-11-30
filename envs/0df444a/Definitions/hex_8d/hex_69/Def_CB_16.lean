-- Prove2me | Definitions.hex_8d.hex_69.Def_CB_16
-- name    : CB_16
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:52:48.424743+00:00
-- url     : https://prove2.me/theorems/8d69e81b-11bb-5975-ab06-ce99f68e42eb
-- title:
--   Coordinating Boundaries library, part 16
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.BR.BridgeRand`, `Solutions.WRAP.Core`, `Solutions.WRAP.Main` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_15`, `Definitions.Def_CB_18`, `Definitions.Def_CB_19`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_62.hex_93.Def_CB_15
import Definitions.hex_b3.hex_95.Def_CB_18
import Definitions.hex_84.hex_1b.Def_CB_19

section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
theorem rand_base (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) :
    ∃ (P : Program) (A D : ℕ), (∀ x, r.eval x ≤ A * (x + 1) ^ D) ∧
      ∀ (I : List ℤ) (cs : ℕ → Bool) (B extra : ℕ), A * (bitSize I + 1) ^ D ≤ B →
      RunBounded P noOracle cs I B (Polynomial.C A * (Polynomial.X + 1) ^ D) extra ∧
        outputAfter P noOracle cs I B = G (I, List.ofFn (fun i : Fin (r.eval (bitSize I)) => cs i)) := by
  obtain ⟨t, s, ht, -, k, Q, hQ, tm, htm⟩ := hG
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  set e := Finite.equivFin Q
  set m := Nat.card Q
  have hPB : PB (fun B => ((B + 8) * 2 ^ 55 + (17 * B + 66 + (2 * k + 102) + (6 * B + 1 + rBound r B) +
      2 * (k * (c * ((6 * B + 1 + rBound r B) + 1) ^ d + 2)) + c * ((6 * B + 1 + rBound r B) + 1) ^ d) +
      4 * B + ((6 * B + 1 + rBound r B) + 1) ^ d + c + m + rBound r B + 20) +
      (63 + 7 * B + (encCost true (2 * k + 102) B B + (S1b r).cost) + (rBound r B * 8 + 2) +
        (encFin.cost + tailCost e tm c d (6 * B + 1 + rBound r B) (17 * B + 64 + (2 * k + 102))) + 23 +
        6 * (c * ((6 * B + 1 + rBound r B) + 1) ^ d) + rBound r B)) := by
    simp only [encCost, encLoopCost, intCost, loopCost, tailCost, decCost, frameCost, tailE, rBound]
    repeat (first | (with_reducible exact PB.const _) | (with_reducible exact PB.id) |
      (with_reducible apply PB.add) | (with_reducible apply PB.mul) | (with_reducible apply PB.pow))
  obtain ⟨A, D, hAD⟩ := hPB.poly
  refine ⟨(mainCodeR e tm (2 * k + 102) r c d).compile 0, A, D, fun x => ?_,
    fun I cs B extra hB => ?_⟩
  · have := hAD x 0
    rw [eval_CX] at this
    have := eval_le_rBound r x
    simp only [add_zero] at *
    omega
  set bs := bitSize I with hbs
  set n := (encList encIntBin I).length with hn
  set L := I.length with hLd
  set N := r.eval bs with hN
  set coins := List.ofFn (fun i : Fin N => cs i) with hcoins
  set w := frame (encList encIntBin I) ++ coins with hw
  have hwP : w = encPair (encList encIntBin) encBits (I, coins) := rfl
  have hL : L ≤ bs := length_le_bitSize I
  have hn3 : n ≤ 3 * bs := length_encList_le I
  have hNr : N ≤ rBound r bs := eval_le_rBound r bs
  have hinB : inBase L = 16 * L + 64 := rfl
  have hwl : w.length = 2 * n + 1 + N := by
    simp only [hw, List.length_append, TM2RAM.length_frame, hcoins, List.length_ofFn]; omega
  set nb := 6 * bs + 1 + rBound r bs with hnb
  have hwnb : w.length ≤ nb := by omega
  set W := (bs + 8) * 2 ^ 55 + (17 * bs + 66 + (2 * k + 102) + nb +
      2 * (k * (c * (nb + 1) ^ d + 2)) + c * (nb + 1) ^ d) +
      4 * bs + (nb + 1) ^ d + c + m + rBound r bs + 20 with hWd
  have hA1 := hAD bs extra
  have hA0 := hAD bs 0
  rw [eval_CX] at hA1 hA0
  simp only [add_zero] at hA0
  rw [← hnb] at hA0 hA1
  have hcomp : tm.Computes w (encList encIntBin (G (I, coins))) := (htm (I, coins)).1
  have hrt : tm.RunsInTime w (t w.length) := (htm (I, coins)).2.1
  have hhalt := halted_of_runsInTime tm w hrt
  have htn := hcd w.length
  have ht' : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none :=
    ⟨t w.length, htn, hhalt⟩
  have hpow : (w.length + 1) ^ d ≤ (nb + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hU : c * (w.length + 1) ^ d ≤ c * (nb + 1) ^ d := Nat.mul_le_mul_left c hpow
  have hlenout : (encList encIntBin (G (I, coins))).length ≤ c * (w.length + 1) ^ d := by
    obtain ⟨u, _, hu⟩ := hcomp
    rw [← hu]
    rcases le_total u (t w.length) with h | h
    · exact le_trans (runFrom_bounds tm w u).2 (by omega)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ h hhalt]
      exact le_trans (runFrom_bounds tm w (t w.length)).2 htn
  have hE : tailE k c d w.length (inBase L + L + (2 * k + 102)) ≤ 17 * bs + 66 + (2 * k + 102) + nb +
      2 * (k * (c * (nb + 1) ^ d + 2)) + c * (nb + 1) ^ d := by
    unfold tailE
    have : k * (c * (w.length + 1) ^ d + 2) ≤ k * (c * (nb + 1) ^ d + 2) := by gcongr
    omega
  have hWe : inBase L + L + (2 * k + 102) + 8 + 2 * n + 2 ^ (bs + 1) < 2 ^ W := by
    have a1 : inBase L + L + (2 * k + 102) + 8 + 2 * n < 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n) :=
      Nat.lt_two_pow_self
    have a2 : 2 ^ (bs + 1) < 2 ^ (bs + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have a3 := pow_add_lt a1 a2
    have a4 : 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n + (bs + 2) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWr : rBound r bs < 2 ^ W := by
    have a1 : rBound r bs < 2 ^ rBound r bs := Nat.lt_two_pow_self
    have a2 : 2 ^ rBound r bs ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWc : inBase L + L + (2 * k + 102) + 1 + (frame (encList encIntBin I)).length + N + 4 < 2 ^ W := by
    rw [TM2RAM.length_frame]
    have a1 : inBase L + L + (2 * k + 102) + 1 + (2 * n + 1) + N + 4 <
        2 ^ (inBase L + L + (2 * k + 102) + 1 + (2 * n + 1) + N + 4) := Nat.lt_two_pow_self
    have a2 : 2 ^ (inBase L + L + (2 * k + 102) + 1 + (2 * n + 1) + N + 4) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWt : 4 * 2 ^ tailE k c d w.length (inBase L + L + (2 * k + 102)) +
      4 * tailE k c d w.length (inBase L + L + (2 * k + 102)) + 64 + (w.length + 1) ^ d + c + m < 2 ^ W := by
    set E := tailE k c d w.length (inBase L + L + (2 * k + 102))
    have b1 : E < 2 ^ E := Nat.lt_two_pow_self
    have b2 : 4 * 2 ^ E + 4 * E + 64 < 2 ^ (E + 7) := by
      have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      rw [pow_add]; omega
    have b3 : (nb + 1) ^ d + c + m < 2 ^ ((nb + 1) ^ d + c + m) := Nat.lt_two_pow_self
    have b4 := pow_add_lt b2 b3
    have b5 : 2 ^ (E + 7 + ((nb + 1) ^ d + c + m) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : growL proPre (2 ^ (bs + 8)) < 2 ^ W := by
    have c1 := growL_le_pow proPre (2 ^ (bs + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at c1
    have hlt : (bs + 8) * 2 ^ 55 < W := by rw [hWd]; omega
    have c2 : 2 ^ ((bs + 8) * 2 ^ 55) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hWq : W ≤ (Polynomial.C (A : ℕ) * (Polynomial.X + 1) ^ D).eval (bs + extra) := by
    rw [eval_CX]; exact le_trans (Nat.le_add_right W _) hA1
  have h1 := S1_sht (W := W) (2 * k + 102) r I (by omega) hWe hWr
  have h2 := S2_sht (W := W) e tm c d w (inBase L + L + (2 * k + 102)) (G (I, coins)) (by omega)
    hcomp ht' hWt
  refine run_rand e tm (2 * k + 102) r c d I cs W _ _ (G (I, coins)) B extra _ (by omega) hM hWq h1
    hWc h2 ?_
  have d1 := encCost_mono (fr := true) (VB := 2 * k + 102) (le_refl bs) hL
  have d2 := tailCost_mono e tm (c := c) (d := d) hwnb
    (show inBase L + L + (2 * k + 102) ≤ 17 * bs + 64 + (2 * k + 102) by omega)
  have d3 := emCost_le (G (I, coins)).length
  have d4 := proCost_le L
  have d5 := length_le_encList (G (I, coins))
  show proCost L + (3 + (encCost true (2 * k + 102) bs L + (S1b r).cost)) +
    (N * (6 + 2) + 2 + (encFin.cost + tailCost e tm c d w.length (inBase L + L + (2 * k + 102)) +
      emCost (G (I, coins)).length)) ≤ B
  omega
theorem bridge_rand (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) :
    ∃ (P : CongruencyTU.Program) (p q : Polynomial ℕ), (∀ x, r.eval x ≤ p.eval x) ∧
      ∀ (I : List ℤ) (c : ℕ → Bool),
        CongruencyTU.RunBounded P CongruencyTU.noOracle c I (p.eval (CongruencyTU.bitSize I)) q 0 ∧
        CongruencyTU.outputAfter P CongruencyTU.noOracle c I (p.eval (CongruencyTU.bitSize I)) =
          G (I, List.ofFn (fun i : Fin (r.eval (CongruencyTU.bitSize I)) => c i)) := by
  obtain ⟨P, A, D, hr, h⟩ := rand_base G hG r
  refine ⟨P, Polynomial.C A * (Polynomial.X + 1) ^ D, Polynomial.C A * (Polynomial.X + 1) ^ D,
    fun x => by rw [eval_CX]; exact hr x, fun I c => ?_⟩
  exact h I c _ 0 (by rw [eval_CX])
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def Wc (bx byy Sz W0 A D : ℕ) : ℕ := (bx + 8) * 2 ^ 55 + W0 + Sz + Nat.size (A * (byy + 1) ^ D) + 16
theorem bigW {Sz Z W X L : ℕ} (hL : L < 2 ^ Z) (hW : Sz + Z + 12 ≤ W)
    (hX : X ≤ 8 * 2 ^ Sz + 8 * L + 64) : X < 2 ^ W := by
  have h1 : 2 ^ Sz ≤ 2 ^ (Sz + Z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Z ≤ 2 ^ (Sz + Z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 2 ^ (Sz + Z) := Nat.one_le_two_pow
  have h4 : 2 ^ (Sz + Z + 7) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (Sz + Z + 7) = 128 * 2 ^ (Sz + Z) := by rw [pow_add]; ring
  omega
theorem rand_core (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) :
    ∃ (mk : St → Program) (A D : ℕ), (∀ x, r.eval x ≤ A * (x + 1) ^ D) ∧
      ∀ (S0 : St) (x y : List ℤ) (Sz W0 T0 : ℕ) (cs : ℕ → Bool) (B extra : ℕ) (q : Polynomial ℕ),
        (∀ z ∈ y, z.natAbs.size ≤ Sz) →
        (∀ z ∈ G (y, List.ofFn (fun i : Fin (r.eval (bitSize y)) => cs i)), z.natAbs.size ≤ Sz) →
        Sz ≤ bitSize y → x.length ≤ y.length →
        (∀ W, W0 ≤ W → SHT W S0 (PreE x (inBase x.length)) (PreE y (inBase x.length)) T0) →
        Wc (bitSize x) (bitSize y) Sz W0 A D ≤ q.eval (bitSize x + extra) →
        proCost x.length + 3 + T0 + A * (bitSize y + 1) ^ D ≤ B →
        RunBounded (mk S0) noOracle cs x B q extra ∧
          outputAfter (mk S0) noOracle cs x B =
            G (y, List.ofFn (fun i : Fin (r.eval (bitSize y)) => cs i)) := by
  obtain ⟨t, s, ht, -, k, Q, hQ, tm, htm⟩ := hG
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  set e := Finite.equivFin Q
  set m := Nat.card Q
  have hPB : PB (fun B => ((17 * B + 66 + (2 * k + 102) + (6 * B + 1 + rBound r B) +
      2 * (k * (c * ((6 * B + 1 + rBound r B) + 1) ^ d + 2)) + c * ((6 * B + 1 + rBound r B) + 1) ^ d) +
      4 * B + ((6 * B + 1 + rBound r B) + 1) ^ d + c + m + rBound r B + 20) +
      ((encCost true (2 * k + 102) B B + (S1b r).cost) + (rBound r B * 8 + 2) +
        (encFin.cost + tailCost e tm c d (6 * B + 1 + rBound r B) (17 * B + 64 + (2 * k + 102))) + 23 +
        6 * (c * ((6 * B + 1 + rBound r B) + 1) ^ d) + rBound r B)) := by
    simp only [encCost, encLoopCost, intCost, loopCost, tailCost, decCost, frameCost, tailE, rBound]
    repeat (first | (with_reducible exact PB.const _) | (with_reducible exact PB.id) |
      (with_reducible apply PB.add) | (with_reducible apply PB.mul) | (with_reducible apply PB.pow))
  obtain ⟨A, D, hAD⟩ := hPB.poly
  refine ⟨fun S0 => (mainCodeP e tm (2 * k + 102) r c d S0).compile 0, A, D, fun x => ?_, ?_⟩
  · have := hAD x 0
    rw [eval_CX] at this
    have := eval_le_rBound r x
    simp only [add_zero] at *
    omega
  intro S0 x I Sz W0 T0 cs B extra q hSy hSo hSzb hxy hS0 hWq0 hB
  set bs := bitSize I with hbs
  set n := (encList encIntBin I).length with hn
  set L := I.length with hLd
  set N := r.eval bs with hN
  set coins := List.ofFn (fun i : Fin N => cs i) with hcoins
  set w := frame (encList encIntBin I) ++ coins with hw
  have hwP : w = encPair (encList encIntBin) encBits (I, coins) := rfl
  have hL : L ≤ bs := length_le_bitSize I
  have hn3 : n ≤ 3 * bs := length_encList_le I
  have hNr : N ≤ rBound r bs := eval_le_rBound r bs
  set iB := inBase x.length with hiB
  have hinB : iB = 16 * x.length + 64 := rfl
  have hwl : w.length = 2 * n + 1 + N := by
    simp only [hw, List.length_append, TM2RAM.length_frame, hcoins, List.length_ofFn]; omega
  set nb := 6 * bs + 1 + rBound r bs with hnb
  have hwnb : w.length ≤ nb := by omega
  have hΛZ : A * (bs + 1) ^ D < 2 ^ Nat.size (A * (bs + 1) ^ D) := Nat.lt_size_self _
  set W := Wc (bitSize x) bs Sz W0 A D with hWd
  have hWge : Sz + Nat.size (A * (bs + 1) ^ D) + 12 ≤ W := by simp only [hWd, Wc]; omega
  have hA0 := hAD bs 0
  rw [eval_CX] at hA0
  simp only [add_zero] at hA0
  rw [← hnb] at hA0
  have hcomp : tm.Computes w (encList encIntBin (G (I, coins))) := (htm (I, coins)).1
  have hrt : tm.RunsInTime w (t w.length) := (htm (I, coins)).2.1
  have hhalt := halted_of_runsInTime tm w hrt
  have htn := hcd w.length
  have ht' : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none :=
    ⟨t w.length, htn, hhalt⟩
  have hpow : (w.length + 1) ^ d ≤ (nb + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hU : c * (w.length + 1) ^ d ≤ c * (nb + 1) ^ d := Nat.mul_le_mul_left c hpow
  have hlenout : (encList encIntBin (G (I, coins))).length ≤ c * (w.length + 1) ^ d := by
    obtain ⟨u, _, hu⟩ := hcomp
    rw [← hu]
    rcases le_total u (t w.length) with h | h
    · exact le_trans (runFrom_bounds tm w u).2 (by omega)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ h hhalt]
      exact le_trans (runFrom_bounds tm w (t w.length)).2 htn
  have hE : tailE k c d w.length (iB + L + (2 * k + 102)) ≤ 17 * bs + 66 + (2 * k + 102) + nb +
      2 * (k * (c * (nb + 1) ^ d + 2)) + c * (nb + 1) ^ d := by
    unfold tailE
    have : k * (c * (w.length + 1) ^ d + 2) ≤ k * (c * (nb + 1) ^ d + 2) := by gcongr
    omega
  have hSz1 : 2 ^ (Sz + 1) = 2 * 2 ^ Sz := by rw [pow_succ]; ring
  have hWe : iB + L + (2 * k + 102) + 8 + 2 * n + 2 ^ (Sz + 1) < 2 ^ W :=
    bigW hΛZ hWge (by omega)
  have hWr : rBound r bs < 2 ^ W := bigW hΛZ hWge (by omega)
  have hWc : iB + L + (2 * k + 102) + 1 + (frame (encList encIntBin I)).length + N + 4 < 2 ^ W := by
    rw [TM2RAM.length_frame]; exact bigW hΛZ hWge (by omega)
  have hWt : 4 * 2 ^ Sz + 4 * tailE k c d w.length (iB + L + (2 * k + 102)) + 64 +
      (w.length + 1) ^ d + c + m < 2 ^ W := bigW hΛZ hWge (by omega)
  have hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W := by
    have c1 := growL_le_pow proPre (2 ^ (bitSize x + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at c1
    have hlt : (bitSize x + 8) * 2 ^ 55 < W := by simp only [hWd, Wc]; omega
    have c2 : 2 ^ ((bitSize x + 8) * 2 ^ 55) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have h0 := hS0 W (by simp only [hWd, Wc]; omega)
  have h1 := S1_shtS (W := W) (S := Sz) (2 * k + 102) r I iB (by omega) (by omega) hSy hWe hWr
  have h2 := S2_shtS (W := W) (Sz := Sz) e tm c d w (iB + L + (2 * k + 102)) (G (I, coins)) (by omega)
    hSo hcomp ht' hWt
  refine run_randP e tm (2 * k + 102) r c d S0 x I cs W T0 _ _ (G (I, coins)) B extra q (by omega) hM
    hWq0 h0 h1 hWc h2 ?_
  have d1 := encCost_mono (fr := true) (VB := 2 * k + 102) hSzb hL
  have d2 := tailCost_mono e tm (c := c) (d := d) hwnb
    (show iB + L + (2 * k + 102) ≤ 17 * bs + 64 + (2 * k + 102) by omega)
  have d3 := emCost_le (G (I, coins)).length
  have d5 := length_le_encList (G (I, coins))
  show proCost x.length + (3 + (T0 + (encCost true (2 * k + 102) Sz L + (S1b r).cost))) +
    (N * (6 + 2) + 2 + (encFin.cost + tailCost e tm c d w.length (iB + L + (2 * k + 102)) +
      emCost (G (I, coins)).length)) ≤ B
  omega
end TM2RAM
end
section
open Classical Turing Turing.MultiTapeTM CongruencyTU
namespace CoordBoundaries.Throughput.WrapImpl
open KColoringFaster.RAM TM2RAM
set_option maxHeartbeats 1000000 in
theorem wrap_proof (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) (hout : ∀ (y : List ℤ) (cs : List Bool), ∀ z ∈ G (y, cs), z.natAbs ≤ Wrap.maxAbs y) :
    ∃ p0 : Polynomial ℕ, ∀ (mode : Bool) (k c : ℕ), ∃ (P : Program) (q : Polynomial ℕ) (c' : ℕ),
      ∀ p : Polynomial ℕ, (∀ x, p0.eval x ≤ p.eval x) → ∀ I : Instance, I.Valid →
        r.eval (bitSize (Wrap.padIn mode k c I)) ≤ (max 1 (Wrap.vOf mode I)) ^ c' * p.eval (N I) ∧
        ∀ cs : Fin ((max 1 (Wrap.vOf mode I)) ^ c' * p.eval (N I)) → Bool,
          RunBounded P noOracle (extendCoins cs) (enc I) ((max 1 (Wrap.vOf mode I)) ^ c' * p.eval (N I)) q 0 ∧
          outputAfter P noOracle (extendCoins cs) (enc I) ((max 1 (Wrap.vOf mode I)) ^ c' * p.eval (N I)) =
            G (Wrap.padIn mode k c I, List.ofFn (fun i : Fin (r.eval (bitSize (Wrap.padIn mode k c I))) =>
              extendCoins cs i)) := by
  obtain ⟨mk, A, D, hrA, hcore⟩ := rand_core G hG r
  refine ⟨Polynomial.C (A + 2000) * (Polynomial.X + 1) ^ (D + 1), fun mode k c => ?_⟩
  set K := Nat.size k with hK
  set Kc := 2 * c + K + 4 with hKc
  set Cq := 2 ^ 59 + 2 * c + 2 * K + 64 + Nat.size A + D * Kc with hCq
  refine ⟨mk (padSt mode k c), Polynomial.C Cq * (Polynomial.X + 1), (c + K + 2) * (D + 1),
    fun p hp I hI => ?_⟩
  have hNI : N I = bitSize (enc I) := rfl
  set Nn := bitSize (enc I) with hNn
  set v := Wrap.vOf mode I with hv
  set y := Wrap.padIn mode k c I with hy
  set c' := (c + K + 2) * (D + 1) with hc'
  have hp0 : (A + 2000) * (Nn + 1) ^ (D + 1) ≤ p.eval (N I) := by
    have := hp (N I); rw [hNI] at this ⊢; simpa using this
  have hmax1 : 1 ≤ (max 1 v) ^ c' := Nat.one_le_pow _ _ (by omega)
  have hlenx : (enc I).length ≤ Nn := length_le_bitSize _
  have main : ∀ (Sz T0 : ℕ), (∀ z ∈ y, z.natAbs.size ≤ Sz) → Sz ≤ bitSize y →
      (enc I).length ≤ y.length →
      (∀ W, W0 I k c ≤ W → SHT W (padSt mode k c) (PreE (enc I) (inBase (enc I).length))
        (PreE y (inBase (enc I).length)) T0) →
      Wc Nn (bitSize y) Sz (W0 I k c) A D ≤ Cq * (Nn + 1) →
      proCost (enc I).length + 3 + T0 + A * (bitSize y + 1) ^ D ≤ (max 1 v) ^ c' * p.eval (N I) →
      r.eval (bitSize y) ≤ (max 1 v) ^ c' * p.eval (N I) ∧
        ∀ cs : Fin ((max 1 v) ^ c' * p.eval (N I)) → Bool,
          RunBounded (mk (padSt mode k c)) noOracle (extendCoins cs) (enc I)
            ((max 1 v) ^ c' * p.eval (N I)) (Polynomial.C Cq * (Polynomial.X + 1)) 0 ∧
          outputAfter (mk (padSt mode k c)) noOracle (extendCoins cs) (enc I)
            ((max 1 v) ^ c' * p.eval (N I)) =
            G (y, List.ofFn (fun i : Fin (r.eval (bitSize y)) => extendCoins cs i)) := by
    intro Sz T0 hSy hSzb hxy hS0 hWc hB
    refine ⟨le_trans (hrA _) (by omega), fun cs => ?_⟩
    refine hcore (padSt mode k c) (enc I) y Sz (W0 I k c) T0 (extendCoins cs) _ 0 _ hSy ?_ hSzb hxy
      hS0 ?_ hB
    · intro z hz
      have h1 := hout _ _ z hz
      have h2 : Wrap.maxAbs y < 2 ^ Sz := maxAbs_lt y Sz (fun z hz => lt_of_size_le (hSy z hz))
      exact size_le_of_lt (lt_of_le_of_lt h1 h2)
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, add_zero]
      exact hWc
  have hW0 : W0 I k c = (2 * c + 4) * (Nn + 1) + K + 16 := rfl
  by_cases hn : I.n ≤ 1
  · 
    have hyx : y = enc I := by rw [hy]; unfold Wrap.padIn; rw [if_pos hn]
    have hby : bitSize y = Nn := by rw [hyx]
    refine main Nn padCostSmall (fun z hz => by rw [hyx] at hz; exact size_le_bitSize_of_mem _ z hz)
      (by rw [hby]) (by rw [hyx]) (fun W hW => by
        have h := pad_small I k c hW mode hn; rwa [show Wrap.padIn mode k c I = y from rfl] at h) ?_ ?_
    · rw [hby]
      have hs := size_mul_pow_le A D (Nn + 1) (Nn + 1) Nat.lt_two_pow_self
      simp only [Wc, hW0]
      have h1 : D * (Nn + 1) ≤ D * Kc * (Nn + 1) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      have := wc_bound Nn K c (Nat.size A) (D * Kc) (Nat.size (A * (Nn + 1) ^ D)) (by omega)
      rw [hCq]; omega
    · rw [hby, padCostSmall_eq]
      have h1 := proCost_le (enc I).length
      have h2 := small_cost A D Nn
      calc proCost (enc I).length + 3 + 7 + A * (Nn + 1) ^ D
          ≤ (A + 2000) * (Nn + 1) ^ (D + 1) := by omega
        _ ≤ p.eval (N I) := hp0
        _ ≤ (max 1 v) ^ c' * p.eval (N I) := Nat.le_mul_of_pos_left _ (by omega)
  · have hn2 : 2 ≤ I.n := by omega
    have hv2 : 2 ≤ v := by
      rw [hv]; unfold Wrap.vOf
      split
      · have := T_pos I hI (by omega); nlinarith
      · omega
    have hyv : y = enc I ++ [(k : ℤ)] ++ List.replicate (v ^ c) 0 := by
      rw [hy]; unfold Wrap.padIn; rw [if_neg hn]
    have hbsy : bitSize y = Nn + (1 + K) + v ^ c := by rw [hyv, bitSize_pad]
    have hmaxv : max 1 v = v := by omega
    refine main (Nn + K) (padCostBig mode c k I.n) ?_ (by rw [hbsy]; omega)
      (by rw [hyv]; simp only [List.length_append, List.length_singleton, List.length_replicate]; omega)
      (fun W hW => by
        have h := pad_big I k c hW mode hn2 (by omega)
        rwa [show Wrap.padIn mode k c I = y from rfl] at h) ?_ ?_
    · intro z hz
      rw [hyv] at hz
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hz
      rcases hz with (hz | rfl) | ⟨-, rfl⟩
      · have := size_le_bitSize_of_mem _ z hz; omega
      · simp [hK]
      · simp
    · have hvc := vpow_lt I mode c
      rw [← hv, ← hNn] at hvc
      have hlt : bitSize y + 1 < 2 ^ (Kc * (Nn + 1)) := by
        rw [hbsy]
        have h1 : Nn + 2 + K < 2 ^ (Nn + K + 2) := by
          have := Nat.lt_two_pow_self (n := Nn + K + 2); omega
        have h2 : 2 ^ (2 * c * Nn + 1) ≤ 2 ^ (2 * c * Nn + Nn + K + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ (Nn + K + 2) ≤ 2 ^ (2 * c * Nn + Nn + K + 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ (2 * c * Nn + Nn + K + 3) ≤ 2 ^ (Kc * (Nn + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by rw [hKc]; nlinarith)
        have h5 : 2 ^ (2 * c * Nn + Nn + K + 3) = 2 * 2 ^ (2 * c * Nn + Nn + K + 2) := by
          rw [pow_succ]; ring
        omega
      have hs := size_mul_pow_le A D (bitSize y + 1) (Kc * (Nn + 1)) hlt
      simp only [Wc, hW0]
      have h3 : D * (Kc * (Nn + 1)) = D * Kc * (Nn + 1) := by ring
      have := wc_bound Nn K c (Nat.size A) (D * Kc) (Nat.size (A * (bitSize y + 1) ^ D)) (by omega)
      rw [hCq]; omega
    · have h1 := proCost_le (enc I).length
      have h2 := padCostBig_le mode c k I.n
      have hnN : I.n ≤ Nn := by
        have := n_lt I
        rw [← hNn] at this
        have h3 : I.n ≤ (enc I).length := by rw [enc_length]; omega
        omega
      have h3 := cost_ineq v Nn K c D A hv2
      rw [hbsy, hmaxv]
      have h4 : (Nn + (1 + K) + v ^ c + 1) = Nn + 2 + K + v ^ c := by ring
      rw [h4]
      calc proCost (enc I).length + 3 + padCostBig mode c k I.n + A * (Nn + 2 + K + v ^ c) ^ D
          ≤ 63 + 7 * Nn + 1000 * (Nn + c + 1) + A * (Nn + 2 + K + v ^ c) ^ D := by nlinarith
        _ ≤ v ^ c' * ((A + 2000) * (Nn + 1) ^ (D + 1)) := h3
        _ ≤ v ^ c' * p.eval (N I) := Nat.mul_le_mul_left _ hp0
theorem avg_prefix_proof (R B : ℕ) (h : R ≤ B) (F : List Bool → ℝ) :
    (∑ cs : Fin B → Bool, F (List.ofFn (fun i : Fin R => extendCoins cs i))) / 2 ^ B =
      (∑ d : Fin R → Bool, F (List.ofFn d)) / 2 ^ R := avg_prefix R B h F
end CoordBoundaries.Throughput.WrapImpl
end


