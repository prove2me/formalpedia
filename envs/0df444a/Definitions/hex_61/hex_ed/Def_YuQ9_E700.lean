-- Prove2me | Definitions.hex_61.hex_ed.Def_YuQ9_E700
-- name    : YuQ9_E700
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T00:49:57.514148+00:00
-- url     : https://prove2.me/theorems/61eda5f2-a9b1-58bf-8daf-19957712c1cb

import Mathlib
import Definitions.hex_c8.hex_d0.Def_QStab_Cert_ClosureDefs
import Definitions.hex_93.hex_d5.Def_QStab_Cert_ClosureSound
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Certified Degree-181 Stein-Kernel Minorants — Pure-`Init` Computational Kernel

Pure-`Init` (zero Mathlib imports, imports only `QStab.Cert.ClosureDefs`) kernel-checked
certificate for Lemma 3.2(2)–(3) (`stein_minorants.json`):

1. `hLo : List Int` (182 coefficients, scaled by `10^{12}`) is certified termwise to satisfy
   `hLo[l] / 10^{12} ≤ 8^l · co[l]` for all `0 ≤ l ≤ 181`, where `co[l]` are the exact
   coefficients of the odd degree-181 Taylor lower polynomial `H(x)` of
   `∫₀⁵ t³ exp(-x t - t²/2) dt`.
2. `hLo(1/8) > 3/8` (certifying `h(1) > 3/8` for Lemma 3.2(2)).
3. All 5 exact rational quartic minorants `p_j(x) = a_j - b_j x + c_j x² - d_j x⁴` satisfy:
   - tail conditions `c_j ≤ 128 d_j` and `p_j(8) ≤ 0` (proving `p_j(x) ≤ 0 < h(x)` for `x ≥ 8`),
   - 4-leaf dyadic Bernstein positivity `hLo(u) - p_j(8 u) ≥ 0` on `u ∈ [0, 1]`
     (leaves `[0, 1/8], [1/8, 1/4], [1/4, 1/2], [1/2, 1]`), proving `p_j(x) ≤ H(x) ≤ h(x)` on `[0, 8]`.
-/

namespace YuQ9.Base97.SteinCert

open QStab.Sec9.CB2

/-- `lcm(1, ..., n)`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (n + 1) (fact n)

def L366 : Nat := 19444108918165205956788772855703468823978402417862118279122534869236817473590430943346408354221093697917836204747920788847160013542507280269722017767736288000
def F181 : Nat := 36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000
def D0 : Nat := 2167041657814910382313186150416776262954544133952875651371881492236371820319687561507165001637234293265672548274173521740469089783181653839232898304795482585422726123773943384890889119753524647500824367195464422268497068661769896656726087082702743707199721428234778607544989832426133161581855519881925422066595751102981629503621138445889995644651817266282465981800303644821972602709976916307334900528588132931107593948892396303659813705100903976779118545848725567317580585561257139262706144195379200000000000000000000000000000000000000000000000
def S12 : Nat := 1000000000000

theorem L366_eq : lcmUpTo 366 = L366 := by decide +kernel
theorem F181_eq : fact 181 = F181 := by decide +kernel
theorem D0_eq : Nat.mul (Nat.mul L366 F181) (Nat.pow 2 181) = D0 := by decide +kernel

/-- Pure-`Nat` inner signed accumulator `(pos, neg)` for `∑_{k=0}^{m} (-1)^{l+k} ...` using `Nat.rec`.
Carries `q = 181! / (l! k!)` and `p2 = 2^{181 - k}` downward from `k = m` to `0`. -/
noncomputable def innerSumNat (l : Nat) (m : Nat) : Nat → Nat → Nat → Nat → Nat × Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat × Nat)
    (fun q p2 pos neg =>
      let val := Nat.mul (Nat.mul (Nat.div L366 (Nat.add l 4)) q) p2
      if Nat.beq (Nat.mod l 2) 0 then (Nat.add pos val, neg) else (pos, Nat.add neg val))
    (fun k ih q p2 pos neg =>
      let k1 := Nat.add k 1
      let d := Nat.add (Nat.add l (Nat.mul 2 k1)) 4
      let val := Nat.mul (Nat.mul (Nat.mul (Nat.div L366 d) q) p2) (Nat.pow 25 k1)
      if Nat.beq (Nat.mod (Nat.add l k1) 2) 0 then
        ih (Nat.mul k1 q) (Nat.mul 2 p2) (Nat.add pos val) neg
      else
        ih (Nat.mul k1 q) (Nat.mul 2 p2) pos (Nat.add neg val))
    m

/-- Check `z * D0 ≤ S12 * (pos - neg) * (625 * 40^l)` purely in `Nat` arithmetic. -/
def checkLeScaled (z : Int) (scale pos neg : Nat) : Bool :=
  let sPos := Nat.mul scale pos
  let sNeg := Nat.mul scale neg
  match z with
  | .ofNat n => Nat.ble (Nat.add (Nat.mul n D0) sNeg) sPos
  | .negSucc n => Nat.ble sNeg (Nat.add sPos (Nat.mul (Nat.add n 1) D0))

/-- Check a list of lower-rounded coefficients against `co[l] * 8^l * S12` for `l = start..181`. -/
noncomputable def checkHLoAux : List Int → Nat → Nat → Bool :=
  @List.rec Int (fun _ => Nat → Nat → Bool)
    (fun l _ => Nat.beq l 182)
    (fun z _ ih l c =>
      let m := Nat.sub 181 l
      let pn := innerSumNat l m c (Nat.pow 2 l) 0 0
      let scale := Nat.mul S12 (Nat.mul 625 (Nat.pow 40 l))
      let cNext := Nat.div (Nat.mul c (Nat.sub 181 l)) (Nat.add l 1)
      checkLeScaled z scale pn.1 pn.2 && ih (Nat.add l 1) cNext)

/-- 182 floor-rounded integer coefficients `⌊10^{12} · 8^l · co[l]⌋` (`l = 0..181`). -/
def hLo : List Int := [
  1999899380364, -30075348199325, 255912587623195, -1603024796451437,
  8179265062150053, -35828253506174511, 139062777498443054, -488330260109910301,
  1574145660108362852, -4707481540682993153, 13163496733580177182, -34626722564640387623,
  86089033593459152267, -203046949140182556548, 455681712888724510630, -975476960615593274849,
  1996023186922496296191, -3910958094649990276184, 7349383082847663697359, -13264126644338935521310,
  23020893300857361027742, -38467596107258498351682, 61955160171602205582877, -96276953206325808605641,
  144497190842679843021122, -209651720363531961415411, 294327786337532171269258, -400159750999454604838844,
  527308973455722348298535, -674019654630421334203422, 836350013010029139398512, -1008164076902494814821778,
  1181433201844405746565859, -1346843774954249867781984, 1494649255492099094526721, -1615654052827345949243825,
  1702185998810593128756352, -1748911042916761816810408, 1753369317660564105684772, -1716160037234707666585512,
  1640762812514352398681413, -1533041822113171380140452, 1400525113725959302946500, -1251576384773663657273385,
  1094578543624780221231980, -937230005888174203831632, 786022600296996910889503, -645932349623984934539881,
  520318998810780819200044, -411002709380749180133246, 318469774469921607106300, -242153750277044694486548,
  180742171552646785709787, -132468974539100939240902, 95365591182243930531182, -67456556623110183371118,
  46896393598955700562595, -32052462930845787118680, 21543193296686013805635, -14243011144756909241482,
  9265085877098936205947, -5931471498338135042926, 3738066697894161862294, -2319564131566502342081,
  1417557339552095000385, -853389160579462385944, 506198015533588197751, -295905168037657587337,
  170503345673756872410, -96860906244656590897, 54260540397850990542, -29979343756904909294,
  16339653846878025501, -8786674378829078220, 4662763571328372143, -2442157936027480998,
  1262664707445671360, -644550496050090032, 324899771488307651, -161745683482761697,
  79537603992198639, -38639628927520422, 18547127590637005, -8797612466887683,
  4124366393420506, -1911227270999644, 875562680448820, -396586414737568,
  177630996460031, -78683462028843, 34473412264383, -14940749855067,
  6406162537984, -2717753319090, 1140923991928, -474007355199,
  194913212898, -79336042019, 31968124117, -12753359438,
  5037736859, -1970568680, 763367874, -292888691,
  111310774, -41906020, 15629973, -5775905,
  2114941, -767414, 275961, -98354,
  34744, -12167, 4223, -1454,
  496, -168, 56, -19,
  6, -3, 0, -1,
  0, -1, 0, -1,
  0, -1, 0, -1,
  0, -1, 0, -1,
  0, -1, 0, -1,
  0, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1, -1, -1,
  -1, -1
]

theorem hLo_length : hLo.length = 182 := by decide +kernel

/-- Every entry `hLo[l] / 10^{12} ≤ 8^l · co[l]` (`l = 0..181`), kernel-checked! -/
theorem hLo_valid : checkHLoAux hLo 0 1 = true := by decide +kernel

/-! ## Minorant Data (`stein_minorants.json`, scaled by `10^{12}`) -/

structure MinorantData where
  a12 : Nat
  b12 : Nat
  c12 : Nat
  d12 : Nat

def minorant0 : MinorantData := ⟨1620921068920, 1962609121626, 722953396459, 30875290995⟩
def minorant1 : MinorantData := ⟨1549469732542, 1782976197519, 611725571318, 22025384679⟩
def minorant2 : MinorantData := ⟨1491735769901, 1645193723073, 529540197064, 16271179549⟩
def minorant3 : MinorantData := ⟨1347910613635, 1320889820058, 344875100254, 6214575320⟩
def minorant4 : MinorantData := ⟨1044759480500, 675324120114, 0, 0⟩

/-- Subtract the quartic `10^{12} · p(8 u)` from the first 5 entries of `hLo`. -/
def subMinorant (m : MinorantData) : List Int → List Int
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest =>
    Int.sub c0 (Int.ofNat m.a12) ::
    Int.add c1 (Int.ofNat (Nat.mul 8 m.b12)) ::
    Int.sub c2 (Int.ofNat (Nat.mul 64 m.c12)) ::
    c3 ::
    Int.add c4 (Int.ofNat (Nat.mul 4096 m.d12)) :: rest
  | l => l

def isNonneg (z : Int) : Bool :=
  match z with
  | .ofNat _ => true
  | .negSucc _ => false

noncomputable def allNonneg : List Int → Bool :=
  @List.rec Int (fun _ => Bool) true (fun a _ ih => isNonneg a && ih)

noncomputable def subL1 (l : List Int) : List Int :=
  subL Int.add (fun x => Int.add x x) 0 l

noncomputable def subR1 (l : List Int) : List Int :=
  subR Int.add (fun x => Int.add x x) l

noncomputable def toBL1 (l : List Int) : List Int :=
  toBL Int.add 0 l

/-- Exact power-basis evaluation at `1/8`, scaled by `8^{181}` (Horner from the right),
so `evalEighthScaled l = 8^{l.length - 1} · evalP l (1/8)`. -/
noncomputable def evalEighthScaled : List Int → Int :=
  @List.rec Int (fun _ => Int) 0 (fun a rest ih =>
    Int.add (Int.mul a (Int.ofNat (Nat.pow 8 rest.length))) ih)

/-- Direct check `H_lo(1) > 3/8` via `8 * evalEighthScaled hLo > 3 * 8^{181} * 10^{12}` (0.01 s!). -/
theorem hLo_at_one_gt : isPos (Int.sub (Int.mul 8 (evalEighthScaled hLo))
    (Int.ofNat (Nat.mul 3 (Nat.mul (Nat.pow 8 181) S12)))) = true := by
  decide +kernel

/-- Check tail conditions (`c ≤ 128 d` and `p(8) ≤ 0`). -/
def checkTail (m : MinorantData) : Bool :=
  Nat.ble m.c12 (Nat.mul 128 m.d12) &&
  Nat.ble (Nat.add m.a12 (Nat.mul 64 m.c12))
          (Nat.add (Nat.mul 8 m.b12) (Nat.mul 4096 m.d12))

/-- Check a 1D degree-181 polynomial on `[0, 1]` using the 4-leaf dyadic tree
`[0, 1/8], [1/8, 1/4], [1/4, 1/2], [1/2, 1]` (each leaf checked independently). -/
noncomputable def checkLeafR (p : List Int) : Bool := allNonneg (subR1 (toBL1 p))
noncomputable def checkLeafLR (p : List Int) : Bool := allNonneg (subR1 (subL1 (toBL1 p)))
noncomputable def checkLeafLLR (p : List Int) : Bool := allNonneg (subR1 (subL1 (subL1 (toBL1 p))))
noncomputable def checkLeafLLL (p : List Int) : Bool := allNonneg (subL1 (subL1 (subL1 (toBL1 p))))

noncomputable def checkMinorant (m : MinorantData) : Bool :=
  let p := subMinorant m hLo
  checkTail m && checkLeafR p && checkLeafLR p && checkLeafLLR p && checkLeafLLL p

theorem minorant0_ok : checkMinorant minorant0 = true := by decide +kernel
theorem minorant1_ok : checkMinorant minorant1 = true := by decide +kernel
theorem minorant2_ok : checkMinorant minorant2 = true := by decide +kernel
theorem minorant3_ok : checkMinorant minorant3 = true := by decide +kernel
theorem minorant4_ok : checkMinorant minorant4 = true := by decide +kernel

end YuQ9.Base97.SteinCert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Real-Number Soundness of the Stein Integral Family and Certified Degree-181 Minorants

This module establishes:

1. `a0 = √(2/π) < 399/500 = kappa`.
2. The Stein integral family `steinI k x = ∫_0^∞ t^k exp(-x t - t² / 2) dt` (`x > -1/4`), its
   recurrence, derivatives, Stein's equation `s'(x) - x s(x) = |x| - a₀`, and the `C²` residual
   `g(x) = s'(x) - |x|` with `g''(x) = -a₀ · steinI 3 |x|`.
3. Odd-order alternating Taylor lower bound `∑_{m=0}^{2M+1} (-1)^m u^m / m! ≤ exp(-u)` (`u ≥ 0`).
4. Soundness of `YuQ9.Base97.SteinCert`:
   - `3 / 8 < steinI 3 1` (`steinI_three_one_gt`),
   - For each of the 5 minorants `m ∈ {minorant0, ..., minorant4}` from `stein_minorants.json`,
     `minorantEval m x ≤ steinI 3 x` for **all** `x ≥ 0` (`minorant_le_steinI3`).
-/

namespace YuQ9.Base97.Stein

open Finset MeasureTheory QStab.Sec9.CB2 YuQ9.Base97.SteinCert

/-! ## Part 1: Rational Constant `a₀ = √(2/π) < 399/500 = κ` -/

/-- `a₀ = √(2 / π)`. -/
noncomputable def a0 : ℝ := Real.sqrt (2 / Real.pi)

/-- `κ = 399 / 500`. -/
noncomputable def kappa : ℝ := 399 / 500

lemma a0_pos : 0 < a0 := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

/-- `a₀ = √(2/π) < 399/500 = κ` (since `π > 3.1415` implies `κ² π > 2`). -/
theorem a0_lt_kappa : a0 < kappa := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  unfold a0 kappa
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
  nlinarith

lemma a0_le_kappa : a0 ≤ kappa := a0_lt_kappa.le

lemma a0_mul_sqrt_pi_div_two : a0 * Real.sqrt (Real.pi / 2) = 1 := by
  unfold a0
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

/-! ## Part 2: Stein Integral Family `steinI k x` and Stein's `C²` Equation -/

/-- `steinI k x = ∫_0^∞ t^k exp(-x t - t² / 2) dt`. -/
noncomputable def steinI (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-x * t - t ^ 2 / 2)

/-- Dominating bound: for `t ≥ 0` and `x ≥ -1/4`,
`t^k exp(-x t - t²/2) ≤ (4^k k! exp 1) exp(-t/2)`. -/
lemma steinI_dom_bound (k : ℕ) {x t : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-x * t - t ^ 2 / 2) ≤
      (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hpow : (t / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t / 4) :=
    Real.pow_div_factorial_le_exp (t / 4) (by linarith) k
  have htk : t ^ k ≤ 4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4) := by
    have h1 : (t / 4) ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))).mp hpow
    rw [div_pow] at h1
    have h2 : t ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) * 4 ^ k :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mp h1
    linarith
  have hexp_le : Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2) ≤
      Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - 1) ^ 2 / 2 := by positivity
    nlinarith
  calc t ^ k * Real.exp (-x * t - t ^ 2 / 2)
      ≤ (4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4)) * Real.exp (-x * t - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)
    _ = 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2)) := by ring
    _ ≤ 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by ring

lemma integrableOn_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_nonneg _))]
    exact steinI_dom_bound k hx ht0

lemma steinI_nonneg (k : ℕ) (x : ℝ) : 0 ≤ steinI k x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (pow_nonneg (le_of_lt ht) k) (Real.exp_nonneg _)

/-- `steinI 0 0 = √(π / 2)`. -/
lemma steinI_zero_zero : steinI 0 0 = Real.sqrt (Real.pi / 2) := by
  unfold steinI
  have hrew : (fun t : ℝ => t ^ 0 * Real.exp (-(0 : ℝ) * t - t ^ 2 / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; simp [div_eq_mul_inv]; ring_nf
  rw [hrew, integral_gaussian_Ioi (1 / 2 : ℝ)]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    show Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
      congr 1; ring]

/-- Tendsto zero at `+∞` for `t^k exp(-x t - t²/2)` when `x ≥ -1/4`. -/
lemma tendsto_steinI_integrand (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t ht =>
      mul_nonneg (pow_nonneg ht k) (Real.exp_nonneg _)⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht => steinI_dom_bound k hx ht⟩) ?_
  have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  simpa using h0.const_mul (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1)

/-- IBP recurrence: `steinI 1 x = 1 - x * steinI 0 x` for `x ≥ -1/4`. -/
lemma steinI_one_eq {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI 1 x = 1 - x * steinI 0 x := by
  let F : ℝ → ℝ := fun t => Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t => (-x * (t ^ 0 * Real.exp (-x * t - t ^ 2 / 2))) -
      (t ^ 1 * Real.exp (-x * t - t ^ 2 / 2))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -x * u - u ^ 2 / 2) (-x - t) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact ha.sub hb
    refine (h1.exp).congr_deriv ?_
    dsimp [F']; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    ((integrableOn_steinI 0 hx).const_mul (-x)).sub (integrableOn_steinI 1 hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using tendsto_steinI_integrand 0 hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0, zero_sub] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t = -x * steinI 0 x - steinI 1 x := by
    dsimp [F', steinI]
    rw [integral_sub ((integrableOn_steinI 0 hx).const_mul (-x)) (integrableOn_steinI 1 hx),
      integral_const_mul]
  linarith

/-- IBP recurrence: `steinI (k + 2) x = (k + 1) * steinI k x - x * steinI (k + 1) x` for `x ≥ -1/4`. -/
lemma steinI_add_two_eq (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI (k + 2) x = ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x := by
  let F : ℝ → ℝ := fun t => t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t =>
    (((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
      x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) -
    t ^ (k + 2) * Real.exp (-x * t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have hpow : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-x * u - u ^ 2 / 2))
        (Real.exp (-x * t - t ^ 2 / 2) * (-x - t)) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact (ha.sub hb).exp
    refine (hpow.mul hexp).congr_deriv ?_
    dsimp [F']; rw [pow_succ _ (k + 1)]; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    (((integrableOn_steinI k hx).const_mul ((k + 1 : ℕ) : ℝ)).sub
      ((integrableOn_steinI (k + 1) hx).const_mul x)).sub (integrableOn_steinI (k + 2) hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := tendsto_steinI_integrand (k + 1) hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x - steinI (k + 2) x := by
    have h1 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI k hx).const_mul _
    have h2 : IntegrableOn (fun t : ℝ => x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI (k + 1) hx).const_mul _
    have h12 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
        x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) := h1.sub h2
    dsimp [F', steinI]
    rw [integral_sub h12 (integrableOn_steinI (k + 2) hx), integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
  linarith

lemma steinI_one_zero : steinI 1 0 = 1 := by
  have := steinI_one_eq (x := 0) (by norm_num); linarith

lemma steinI_two_zero : steinI 2 0 = Real.sqrt (Real.pi / 2) := by
  have h := steinI_add_two_eq 0 (x := 0) (by norm_num)
  rw [steinI_zero_zero] at h
  simp only [zero_add, Nat.cast_one, one_mul, zero_mul, sub_zero] at h
  exact h

/-- Differentiation under the integral sign: `(steinI k)'(x) = -steinI (k + 1) x` for `x > -1/8`. -/
lemma hasDerivAt_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 8 : ℝ) < x) :
    HasDerivAt (steinI k) (-steinI (k + 1) x) x := by
  let F : ℝ → ℝ → ℝ := fun y t => t ^ k * Real.exp (-y * t - t ^ 2 / 2)
  let F' : ℝ → ℝ → ℝ := fun y t => -(t ^ (k + 1) * Real.exp (-y * t - t ^ 2 / 2))
  let bound : ℝ → ℝ := fun t => (4 ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hball_ge : ∀ y ∈ Metric.ball x (1 / 8), -(1 / 4 : ℝ) ≤ y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := F) (F' := F') (x₀ := x) (s := Metric.ball x (1 / 8)) (bound := bound)
    (Metric.ball_mem_nhds x hε)
    (Filter.Eventually.of_forall fun y =>
      ((continuous_pow k).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable)
    (integrableOn_steinI k (by linarith))
    (((continuous_pow (k + 1)).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht0 : 0 ≤ t := le_of_lt ht
      dsimp [F', bound]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 (k + 1)) (Real.exp_nonneg _))]
      exact steinI_dom_bound (k + 1) (hball_ge y hy) ht0)
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _)
    (Filter.Eventually.of_forall fun t y _ => by
      dsimp [F, F']
      have hlin : HasDerivAt (fun u : ℝ => -u * t - t ^ 2 / 2) (-t) y := by
        refine (((hasDerivAt_id' y).neg.mul_const t).sub_const (t ^ 2 / 2)).congr_deriv ?_; ring
      refine ((hlin.exp).const_mul (t ^ k)).congr_deriv ?_
      rw [pow_succ]; ring)
  have heq : ∫ t in Set.Ioi (0 : ℝ), F' x t = -steinI (k + 1) x := by
    dsimp [F', steinI]; exact integral_neg _
  rw [heq] at h
  exact h.2

/-- Stein solution `s(x)` (odd on `ℝ`), `s'(x)`, `g(x) = s'(x) - |x|` (even, `C²`), `g'(x)`, `g''(x)`. -/
noncomputable def steinS (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 0 x - 1 else -(a0 * steinI 0 (-x) - 1)

noncomputable def steinS' (x : ℝ) : ℝ := -a0 * steinI 1 |x|

noncomputable def steinG (x : ℝ) : ℝ := -a0 * steinI 1 |x| - |x|

noncomputable def steinG' (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 2 x - 1 else -(a0 * steinI 2 (-x) - 1)

noncomputable def steinG'' (x : ℝ) : ℝ := -a0 * steinI 3 |x|

lemma steinS_zero : steinS 0 = 0 := by
  simp only [steinS, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinG'_zero : steinG' 0 = 0 := by
  simp only [steinG', le_refl, ↓reduceIte, steinI_two_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinS_neg (x : ℝ) : steinS (-x) = -steinS x := by
  unfold steinS
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]
  · simp only [neg_zero, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self, neg_zero]
  · rw [if_neg (by linarith), if_pos hx.le, neg_neg]

lemma steinG_neg (x : ℝ) : steinG (-x) = steinG x := by simp [steinG]

lemma steinS'_eq (x : ℝ) : steinS' x = |x| + steinG x := by unfold steinS' steinG; ring

/-- Stein's equation everywhere on `ℝ`: `s'(x) - x s(x) = |x| - a₀`. -/
theorem stein_eq (x : ℝ) : steinS' x - x * steinS x = |x| - a0 := by
  unfold steinS' steinS
  split_ifs with hx
  · rw [abs_of_nonneg hx, steinI_one_eq (by linarith)]; ring
  · push Not at hx
    rw [abs_of_neg hx, steinI_one_eq (by linarith)]; ring

/-- Helper: glue left and right derivatives at `0`. -/
lemma hasDerivAt_zero_of_Iic_Ici {f : ℝ → ℝ} {d : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic 0) 0) (hR : HasDerivWithinAt f d (Set.Ici 0) 0) :
    HasDerivAt f d 0 := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

theorem hasDerivAt_steinS (x : ℝ) : HasDerivAt steinS (steinS' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinS =ᶠ[nhds x] fun y => -(a0 * steinI 0 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinS, not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-x) * (-1)) x :=
        (hasDerivAt_steinI 0 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinS', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinS (fun y => -(a0 * steinI 0 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinS_zero, neg_zero, steinI_zero_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinS, not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 0 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinS (fun y => a0 * steinI 0 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinS, Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 0) 0 := by
        refine (((hasDerivAt_steinI 0 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinS =ᶠ[nhds x] fun y => a0 * steinI 0 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinS, le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 x) x := by
      refine (((hasDerivAt_steinI 0 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinS', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG (x : ℝ) : HasDerivAt steinG (steinG' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 (-y) + y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [steinG, abs_of_neg (Set.mem_Iio.mp hy)]; ring
    have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) (-(a0 * steinI 2 (-x) - 1)) x := by
      have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-x) * (-1)) x :=
        (hasDerivAt_steinI 1 (by linarith)).comp x (hasDerivAt_neg x)
      refine ((h1.const_mul (-a0)).add (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_neg (not_le.mpr hx)]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 (-y) + y) (Set.Iic 0) :=
        fun y hy => by simp only [steinG, abs_of_nonpos (Set.mem_Iic.mp hy)]; ring
      have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) 0 0 := by
        have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 1 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine ((h1.const_mul (-a0)).add (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 y - y) (Set.Ici 0) :=
        fun y hy => by simp only [steinG, abs_of_nonneg (Set.mem_Ici.mp hy)]
      have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) 0 0 := by
        refine (((hasDerivAt_steinI 1 (by norm_num)).const_mul (-a0)).sub (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 y - y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [steinG, abs_of_pos (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) (a0 * steinI 2 x - 1) x := by
      refine (((hasDerivAt_steinI 1 (by linarith)).const_mul (-a0)).sub (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_pos hx.le]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG' (x : ℝ) : HasDerivAt steinG' (steinG'' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG' =ᶠ[nhds x] fun y => -(a0 * steinI 2 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinG', not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-x) * (-1)) x :=
        (hasDerivAt_steinI 2 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinG'', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG' (fun y => -(a0 * steinI 2 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinG'_zero, neg_zero, steinI_two_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinG', not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 2 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG' (fun y => a0 * steinI 2 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinG', Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 0) 0 := by
        refine (((hasDerivAt_steinI 2 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG' =ᶠ[nhds x] fun y => a0 * steinI 2 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinG', le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 x) x := by
      refine (((hasDerivAt_steinI 2 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinG'', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev

/-! ## Part 3: Odd Alternating Taylor Lower Bound & Degree-181 Integral Comparison -/

/-- For any `N : ℕ` and `u ≥ 0`, the alternating Taylor remainder of `exp(-u)` satisfies:
even partial sums `≥ exp(-u)` and odd partial sums `≤ exp(-u)`. -/
lemma exp_neg_taylor_bounds : ∀ (M : ℕ) {u : ℝ}, 0 ≤ u →
    (∑ m ∈ range (2 * M + 1), (-1 : ℝ) ^ m * u ^ m / (Nat.factorial m : ℝ) ≥ Real.exp (-u)) ∧
    (∑ m ∈ range (2 * M + 2), (-1 : ℝ) ^ m * u ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (-u)) := by
  intro M
  induction M with
  | zero =>
    intro u hu
    constructor
    · simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one, ge_iff_le]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · simp only [mul_zero, zero_add, Finset.sum_range_succ, pow_zero,
        pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, neg_mul,
        one_mul]
      linarith [Real.add_one_le_exp (-u)]
  | succ M ih =>
    have hstep_deriv : ∀ (n : ℕ) (x : ℝ),
        HasDerivAt (fun t => Real.exp (-t) - ∑ m ∈ range (n + 2), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ))
          (-(Real.exp (-x) - ∑ m ∈ range (n + 1), (-1 : ℝ) ^ m * x ^ m / (Nat.factorial m : ℝ))) x := by
      intro n x
      have he : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hs : HasDerivAt (fun t => ∑ m ∈ range (n + 2), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ))
          (∑ m ∈ range (n + 1), (-1 : ℝ) ^ (m + 1) * x ^ m / (Nat.factorial m : ℝ)) x := by
        have hsum := HasDerivAt.fun_sum (u := range (n + 2))
          (A := fun m t => (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ))
          (A' := fun m => if m = 0 then 0 else (-1 : ℝ) ^ m * x ^ (m - 1) / (Nat.factorial (m - 1) : ℝ))
          (x := x) fun m _ => by
            rcases m with _ | m
            · simpa using hasDerivAt_const x (1 : ℝ)
            · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              refine ((((hasDerivAt_pow (m + 1) x).const_mul ((-1 : ℝ) ^ (m + 1))).div_const
                (Nat.factorial (m + 1) : ℝ))).congr_deriv ?_
              rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
              have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
              field_simp [hne]
        refine hsum.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp
      refine (he.sub hs).congr_deriv ?_
      have hneg : ∑ m ∈ range (n + 1), (-1 : ℝ) ^ (m + 1) * x ^ m / (Nat.factorial m : ℝ) =
          -(∑ m ∈ range (n + 1), (-1 : ℝ) ^ m * x ^ m / (Nat.factorial m : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
      linarith
    have heven : ∀ u ≥ 0,
        Real.exp (-u) ≤ ∑ m ∈ range (2 * (M + 1) + 1), (-1 : ℝ) ^ m * u ^ m / (Nat.factorial m : ℝ) := by
      intro u hu
      let g : ℝ → ℝ := fun t => Real.exp (-t) - ∑ m ∈ range (2 * M + 3), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ)
      have hanti : AntitoneOn g (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun t => (hstep_deriv (2 * M + 1) t).continuousAt).continuousOn
        · exact fun t _ => (hstep_deriv (2 * M + 1) t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hstep_deriv (2 * M + 1) t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          linarith [(ih ht0).2]
      have h := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
      have hg0 : g 0 = 0 := by
        dsimp [g]; rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
        simp [Finset.sum_eq_zero]
      rw [hg0] at h
      have hidx : 2 * (M + 1) + 1 = 2 * M + 3 := by omega
      rw [hidx]; dsimp [g] at h; linarith
    intro u hu
    refine ⟨heven u hu, ?_⟩
    let h : ℝ → ℝ := fun t => Real.exp (-t) - ∑ m ∈ range (2 * M + 4), (-1 : ℝ) ^ m * t ^ m / (Nat.factorial m : ℝ)
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun t => (hstep_deriv (2 * M + 2) t).continuousAt).continuousOn
      · exact fun t _ => (hstep_deriv (2 * M + 2) t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hstep_deriv (2 * M + 2) t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hidx : 2 * M + 2 + 1 = 2 * (M + 1) + 1 := by omega
        rw [hidx]
        linarith [heven t ht0]
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    have hh0 : h 0 = 0 := by
      dsimp [h]; rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
    rw [hh0] at hle
    have hidx : 2 * (M + 1) + 2 = 2 * M + 4 := by omega
    rw [hidx]; dsimp [h] at hle; linarith

/-- Exact degree-181 coefficient `co l = ∑_{k=0}^{181-l} (-1)^{l+k} 5^{l+2k+4} / (l! k! 2^k (l+2k+4))`. -/
noncomputable def co181 (l : ℕ) : ℝ :=
  ∑ k ∈ range (182 - l),
    (-1 : ℝ) ^ (l + k) * (5 : ℝ) ^ (l + 2 * k + 4) /
      ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ))

lemma poly_tay_expand (N : ℕ) (x t : ℝ) :
    t ^ 3 * ∑ m ∈ range N, (-1 : ℝ) ^ m * (x * t + t ^ 2 / 2) ^ m / (Nat.factorial m : ℝ) =
      ∑ m ∈ range N, ∑ l ∈ range (m + 1),
        ((-1 : ℝ) ^ m * x ^ l /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) * (2 : ℝ) ^ (m - l))) *
          t ^ (l + 2 * (m - l) + 3) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch : (m.choose l : ℝ) / (Nat.factorial m : ℝ) =
      1 / ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hlm
    have hreal : (m.choose l : ℝ) * (Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) =
        (Nat.factorial m : ℝ) := by exact_mod_cast hnat
    have hne1 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hne2 : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hne3 : (Nat.factorial (m - l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_div_iff hne1 (mul_ne_zero hne2 hne3)]
    linarith
  rw [mul_pow, div_pow, ← pow_mul]
  have hpowt : t ^ 3 * (t ^ l * t ^ (2 * (m - l))) = t ^ (l + 2 * (m - l) + 3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc t ^ 3 * ((-1 : ℝ) ^ m * (x ^ l * t ^ l * (t ^ (2 * (m - l)) / 2 ^ (m - l)) *
          (m.choose l : ℝ)) / (Nat.factorial m : ℝ))
      = ((-1 : ℝ) ^ m * x ^ l / 2 ^ (m - l)) * ((m.choose l : ℝ) / (Nat.factorial m : ℝ)) *
          (t ^ 3 * (t ^ l * t ^ (2 * (m - l)))) := by ring
    _ = ((-1 : ℝ) ^ m * x ^ l / 2 ^ (m - l)) *
          (1 / ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ))) *
          t ^ (l + 2 * (m - l) + 3) := by rw [hch, hpowt]
    _ = _ := by ring

lemma poly_integral_eq (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..5,
        (t ^ 3 * ∑ m ∈ range N, (-1 : ℝ) ^ m * (x * t + t ^ 2 / 2) ^ m / (Nat.factorial m : ℝ)) =
      ∑ l ∈ range N,
        (∑ k ∈ range (N - l),
          (-1 : ℝ) ^ (l + k) * (5 : ℝ) ^ (l + 2 * k + 4) /
            ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ))) *
          x ^ l := by
  simp_rw [poly_tay_expand N x]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro m _
    exact (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow _)).intervalIntegrable 0 5
  have hinner : ∀ m ∈ range N,
      ∫ t in (0 : ℝ)..5, ∑ l ∈ range (m + 1),
        ((-1 : ℝ) ^ m * x ^ l /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) * (2 : ℝ) ^ (m - l))) *
          t ^ (l + 2 * (m - l) + 3) =
      ∑ l ∈ range (m + 1),
        ((-1 : ℝ) ^ m * (5 : ℝ) ^ (l + 2 * (m - l) + 4) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m - l) : ℝ) * (2 : ℝ) ^ (m - l) *
            ((l + 2 * (m - l) + 4 : ℕ) : ℝ))) * x ^ l := by
    intro m _
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro l _
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 5
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (l + 2 * (m - l) + 3 + 1) = 0 := zero_pow (by omega)
    rw [h0, sub_zero, ← Nat.cast_add_one,
      show l + 2 * (m - l) + 3 + 1 = l + 2 * (m - l) + 4 by omega]
    ring
  rw [Finset.sum_congr rfl hinner]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨m₁, l₁⟩ hp₁ ⟨m₂, l₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hl : l₁ = l₂ := congrArg Sigma.fst heq
    subst hl
    have hk : m₁ - l₁ = m₂ - l₁ := by simpa using congrArg Sigma.snd heq
    have hm : m₁ = m₂ := by omega
    subst hm; rfl
  · intro ⟨l, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨l + k, l⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · ext <;> simp
  · intro ⟨m, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hlm : l + (m - l) = m := by omega
    rw [hlm]

/-- The degree-181 Taylor lower polynomial lies below `steinI 3 x` for all `x ≥ 0`. -/
theorem poly181_le_steinI3 {x : ℝ} (hx : 0 ≤ x) :
    ∑ l ∈ range 182, co181 l * x ^ l ≤ steinI 3 x := by
  have htrunc : ∫ t in (0 : ℝ)..5, t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) ≤ steinI 3 x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5)]
    unfold steinI
    exact setIntegral_mono_set (integrableOn_steinI 3 (by linarith))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (pow_nonneg (le_of_lt ht) 3) (Real.exp_nonneg _))
      (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  let tay : ℝ → ℝ := fun t => t ^ 3 *
      ∑ m ∈ range 182, (-1 : ℝ) ^ m * (x * t + t ^ 2 / 2) ^ m / (Nat.factorial m : ℝ)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 5, tay t ≤ t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) := by
    intro t ht
    have hu : 0 ≤ x * t + t ^ 2 / 2 := by nlinarith [ht.1]
    have h1 := (exp_neg_taylor_bounds 90 hu).2
    have heq : -(x * t + t ^ 2 / 2) = -x * t - t ^ 2 / 2 := by ring
    rw [heq] at h1
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg ht.1 3)
  have hint_tay : IntervalIntegrable tay volume 0 5 := by
    apply Continuous.intervalIntegrable
    exact (continuous_pow 3).mul (continuous_finsetSum _ fun m _ =>
      (continuous_const.mul (((continuous_const.mul continuous_id).add
        ((continuous_pow 2).div_const 2)).pow m)).div_const _)
  have hint_rhs : IntervalIntegrable (fun t : ℝ => t ^ 3 * Real.exp (-x * t - t ^ 2 / 2)) volume 0 5 :=
    ((continuous_pow 3).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).intervalIntegrable 0 5
  have hint_le : ∫ t in (0 : ℝ)..5, tay t ≤ ∫ t in (0 : ℝ)..5, t ^ 3 * Real.exp (-x * t - t ^ 2 / 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hint_tay hint_rhs hpt
  have heval : ∫ t in (0 : ℝ)..5, tay t = ∑ l ∈ range 182, co181 l * x ^ l := poly_integral_eq 182 x
  linarith

/-! ## Part 4: Real-Number Soundness of `SteinCert` (`hLo`, `h(1) > 3/8`, and 5 Minorants) -/

lemma fact_eq_factorial : ∀ n : ℕ, SteinCert.fact n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp only [SteinCert.fact, Nat.factorial_succ, fact_eq_factorial n]; rfl

lemma dvd_lcmUpTo : ∀ {n d : ℕ}, 1 ≤ d → d ≤ n → d ∣ SteinCert.lcmUpTo n
  | 0, _, h1, h2 => by omega
  | n + 1, d, h1, h2 => by
    simp only [SteinCert.lcmUpTo]
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (dvd_lcmUpTo h1 (Nat.lt_succ_iff.mp hlt)) (Nat.dvd_lcm_left _ _)

lemma lcmUpTo_pos : ∀ n : ℕ, 0 < SteinCert.lcmUpTo n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.lcm_pos (lcmUpTo_pos n) (Nat.succ_pos n)

lemma L366_pos : 0 < SteinCert.L366 := by rw [← L366_eq]; exact lcmUpTo_pos 366
lemma F181_pos : 0 < SteinCert.F181 := by rw [← F181_eq, fact_eq_factorial]; exact Nat.factorial_pos 181
lemma D0_pos : 0 < SteinCert.D0 := by
  rw [← D0_eq]; exact Nat.mul_pos (Nat.mul_pos L366_pos F181_pos) (Nat.pow_pos (by norm_num))

lemma Int_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
lemma Nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma Nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma Nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma D0_cast_real : (SteinCert.D0 : ℝ) = (SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181 := by
  have h := congrArg (Nat.cast (R := ℝ)) SteinCert.D0_eq.symm
  simpa only [Nat_mul_eq, Nat_pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

lemma nat_beq_mod2_iff (n : ℕ) : (Nat.beq (Nat.mod n 2) 0 = true) ↔ Even n := by
  change (Nat.beq (n % 2) 0 = true) ↔ Even n
  rw [Nat.beq_eq, Nat.even_iff]

/-- Real-number value of `innerSumNat l m q p2 pos neg`:
`(res.1 - res.2) / D0 = (pos - neg) / D0 + ∑_{k ≤ m} (-1)^{l+k} 25^k / (l! k! 2^k (l + 2k + 4))`. -/
lemma innerSumNat_spec (l : ℕ) : ∀ (m q p2 pos neg : ℕ),
    l + m ≤ 181 →
    q * (Nat.factorial l * Nat.factorial m) = SteinCert.F181 →
    p2 * 2 ^ m = 2 ^ 181 →
    (((SteinCert.innerSumNat l m q p2 pos neg).1 : ℝ) -
     ((SteinCert.innerSumNat l m q p2 pos neg).2 : ℝ)) / (SteinCert.D0 : ℝ) =
      ((pos : ℝ) - (neg : ℝ)) / (SteinCert.D0 : ℝ) +
      ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ (l + k) * (25 : ℝ) ^ k /
          ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro q p2 pos neg hlm hq hp2
    have hd_dvd : (l + 4) ∣ SteinCert.L366 := by
      rw [← L366_eq]; exact dvd_lcmUpTo (by omega) (by omega)
    have hdiv_L : ((SteinCert.L366 / (l + 4) : ℕ) : ℝ) * ((l + 4 : ℕ) : ℝ) = (SteinCert.L366 : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel hd_dvd)
      simpa only [Nat.cast_mul] using h
    have hq_real : (q : ℝ) * (Nat.factorial l : ℝ) = (SteinCert.F181 : ℝ) := by
      have hq' : q * Nat.factorial l = SteinCert.F181 := by simpa using hq
      have h := congrArg (Nat.cast (R := ℝ)) hq'
      simpa only [Nat.cast_mul] using h
    have hp2_real : (p2 : ℝ) = (2 : ℝ) ^ 181 := by
      have hp2' : p2 = 2 ^ 181 := by simpa using hp2
      have h := congrArg (Nat.cast (R := ℝ)) hp2'
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hval_div : ((((SteinCert.L366 / (l + 4)) * q * p2 : ℕ) : ℝ)) / (SteinCert.D0 : ℝ) =
        1 / ((Nat.factorial l : ℝ) * ((l + 4 : ℕ) : ℝ)) := by
      have hD0ne : (SteinCert.D0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D0_pos.ne'
      have hfl : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hl4 : ((l + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hD0ne (mul_ne_zero hfl hl4), D0_cast_real, Nat.cast_mul, Nat.cast_mul, hp2_real]
      calc ((SteinCert.L366 / (l + 4) : ℕ) : ℝ) * (q : ℝ) * (2 : ℝ) ^ 181 * ((Nat.factorial l : ℝ) * ((l + 4 : ℕ) : ℝ))
          = (((SteinCert.L366 / (l + 4) : ℕ) : ℝ) * ((l + 4 : ℕ) : ℝ)) * ((q : ℝ) * (Nat.factorial l : ℝ)) * (2 : ℝ) ^ 181 := by ring
        _ = (SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181 := by rw [hdiv_L, hq_real]
        _ = 1 * ((SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181) := by ring
    have hstep : SteinCert.innerSumNat l 0 q p2 pos neg =
        let val := (SteinCert.L366 / (l + 4)) * q * p2
        if Nat.beq (Nat.mod l 2) 0 then (pos + val, neg) else (pos, neg + val) := rfl
    rw [hstep]
    dsimp only
    simp only [zero_add, Finset.sum_range_one, add_zero, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one]
    by_cases he : Nat.beq (Nat.mod l 2) 0 = true
    · rw [if_pos he]
      have hev : Even l := (nat_beq_mod2_iff l).mp he
      rw [hev.neg_one_pow, Nat.cast_add, add_sub_right_comm, add_div, hval_div]
    · rw [if_neg he]
      have hodd : Odd l := Nat.not_even_iff_odd.mp (fun h => he ((nat_beq_mod2_iff l).mpr h))
      rw [hodd.neg_one_pow, Nat.cast_add, sub_add_eq_sub_sub, sub_div, hval_div]
      ring
  | succ m ih =>
    intro q p2 pos neg hlm hq hp2
    have hd_dvd : (l + 2 * (m + 1) + 4) ∣ SteinCert.L366 := by
      rw [← L366_eq]; exact dvd_lcmUpTo (by omega) (by omega)
    have hdiv_L : ((SteinCert.L366 / (l + 2 * (m + 1) + 4) : ℕ) : ℝ) * ((l + 2 * (m + 1) + 4 : ℕ) : ℝ) =
        (SteinCert.L366 : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel hd_dvd)
      simpa only [Nat.cast_mul] using h
    have hq_real : (q : ℝ) * ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ)) = (SteinCert.F181 : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hq
      simpa only [Nat.cast_mul] using h
    have hp2_real : (p2 : ℝ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ 181 := by
      have h := congrArg (Nat.cast (R := ℝ)) hp2
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hq_next : ((m + 1) * q) * (Nat.factorial l * Nat.factorial m) = SteinCert.F181 := by
      rw [← hq, Nat.factorial_succ]; ring
    have hp2_next : (2 * p2) * 2 ^ m = 2 ^ 181 := by
      rw [← hp2, pow_succ]; ring
    have hval_div : ((((SteinCert.L366 / (l + 2 * (m + 1) + 4)) * q * p2 * 25 ^ (m + 1) : ℕ) : ℝ)) /
        (SteinCert.D0 : ℝ) =
        (25 : ℝ) ^ (m + 1) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) *
            ((l + 2 * (m + 1) + 4 : ℕ) : ℝ)) := by
      have hD0ne : (SteinCert.D0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D0_pos.ne'
      have hden_ne : (Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) *
          ((l + 2 * (m + 1) + 4 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hD0ne hden_ne, D0_cast_real, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      calc ((SteinCert.L366 / (l + 2 * (m + 1) + 4) : ℕ) : ℝ) * (q : ℝ) * (p2 : ℝ) * (25 : ℝ) ^ (m + 1) *
            ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) *
              ((l + 2 * (m + 1) + 4 : ℕ) : ℝ))
          = (((SteinCert.L366 / (l + 2 * (m + 1) + 4) : ℕ) : ℝ) * ((l + 2 * (m + 1) + 4 : ℕ) : ℝ)) *
            ((q : ℝ) * ((Nat.factorial l : ℝ) * (Nat.factorial (m + 1) : ℝ))) *
            ((p2 : ℝ) * (2 : ℝ) ^ (m + 1)) * (25 : ℝ) ^ (m + 1) := by ring
        _ = (SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181 * (25 : ℝ) ^ (m + 1) := by
            rw [hdiv_L, hq_real, hp2_real]
        _ = (25 : ℝ) ^ (m + 1) * ((SteinCert.L366 : ℝ) * (SteinCert.F181 : ℝ) * (2 : ℝ) ^ 181) := by ring
    have hstep : SteinCert.innerSumNat l (m + 1) q p2 pos neg =
        let val := (SteinCert.L366 / (l + 2 * (m + 1) + 4)) * q * p2 * 25 ^ (m + 1)
        if Nat.beq (Nat.mod (l + (m + 1)) 2) 0 then
          SteinCert.innerSumNat l m ((m + 1) * q) (2 * p2) (pos + val) neg
        else
          SteinCert.innerSumNat l m ((m + 1) * q) (2 * p2) pos (neg + val) := rfl
    rw [hstep, Finset.sum_range_succ]
    dsimp only
    by_cases he : Nat.beq (Nat.mod (l + (m + 1)) 2) 0 = true
    · rw [if_pos he, ih ((m + 1) * q) (2 * p2) _ neg (by omega) hq_next hp2_next]
      have hev : Even (l + (m + 1)) := (nat_beq_mod2_iff (l + (m + 1))).mp he
      rw [hev.neg_one_pow, one_mul, Nat.cast_add, add_sub_right_comm, add_div, hval_div]
      ring
    · rw [if_neg he, ih ((m + 1) * q) (2 * p2) pos _ (by omega) hq_next hp2_next]
      have hodd : Odd (l + (m + 1)) := Nat.not_even_iff_odd.mp (fun h => he ((nat_beq_mod2_iff _).mpr h))
      rw [hodd.neg_one_pow, neg_mul, one_mul, Nat.cast_add, sub_add_eq_sub_sub, sub_div, hval_div]
      ring

lemma checkLeScaled_spec {z : ℤ} {scale pos neg : ℕ}
    (h : SteinCert.checkLeScaled z scale pos neg = true) :
    (z : ℝ) * (SteinCert.D0 : ℝ) ≤ (scale : ℝ) * ((pos : ℝ) - (neg : ℝ)) := by
  unfold SteinCert.checkLeScaled at h
  cases z with
  | ofNat n =>
    simp only [Nat.ble_eq] at h
    have hr : (n : ℝ) * (SteinCert.D0 : ℝ) + (scale : ℝ) * (neg : ℝ) ≤ (scale : ℝ) * (pos : ℝ) := by
      exact_mod_cast h
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    linarith
  | negSucc n =>
    simp only [Nat.ble_eq] at h
    have hr : (scale : ℝ) * (neg : ℝ) ≤ (scale : ℝ) * (pos : ℝ) + ((n + 1 : ℕ) : ℝ) * (SteinCert.D0 : ℝ) := by
      exact_mod_cast h
    rw [Int.cast_negSucc]
    push_cast at hr ⊢
    linarith

lemma checkHLoAux_sound : ∀ (L : List ℤ) (l c : ℕ),
    SteinCert.checkHLoAux L l c = true →
    l + L.length = 182 →
    c = Nat.choose 181 l →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      evalP L u / (SteinCert.S12 : ℝ) ≤
        ∑ j ∈ range L.length, co181 (l + j) * (8 : ℝ) ^ (l + j) * u ^ j := by
  intro L
  induction L with
  | nil =>
    intro l c _ _ _ u _ _
    simp [evalP]
  | cons z rest ih =>
    intro l c hchk hlen hc u hu0 hu1
    have hstep : SteinCert.checkHLoAux (z :: rest) l c =
        let m := 181 - l
        let pn := SteinCert.innerSumNat l m c (2 ^ l) 0 0
        let scale := SteinCert.S12 * (625 * 40 ^ l)
        let cNext := c * (181 - l) / (l + 1)
        SteinCert.checkLeScaled z scale pn.1 pn.2 && SteinCert.checkHLoAux rest (l + 1) cNext := rfl
    rw [hstep, Bool.and_eq_true] at hchk
    obtain ⟨hz_ok, hrest_ok⟩ := hchk
    have hl_le : l ≤ 181 := by simp only [List.length_cons] at hlen; omega
    have hq : c * (Nat.factorial l * Nat.factorial (181 - l)) = SteinCert.F181 := by
      rw [hc, ← F181_eq, fact_eq_factorial, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hl_le
    have hp2 : 2 ^ l * 2 ^ (181 - l) = 2 ^ 181 := by
      rw [← pow_add]; congr 1; omega
    have hpn := innerSumNat_spec l (181 - l) c (2 ^ l) 0 0 (by omega) hq hp2
    simp only [Nat.cast_zero, sub_self, zero_div, zero_add] at hpn
    have hle_z := checkLeScaled_spec hz_ok
    have hD0_pos : (0 : ℝ) < (SteinCert.D0 : ℝ) := Nat.cast_pos.mpr D0_pos
    have hS12_pos : (0 : ℝ) < (SteinCert.S12 : ℝ) := by unfold SteinCert.S12; positivity
    have hz_bound : (z : ℝ) / (SteinCert.S12 : ℝ) ≤ co181 l * (8 : ℝ) ^ l := by
      have h1 : (z : ℝ) ≤ ((SteinCert.S12 * (625 * 40 ^ l) : ℕ) : ℝ) *
          (((SteinCert.innerSumNat l (181 - l) c (2 ^ l) 0 0).1 : ℝ) -
           ((SteinCert.innerSumNat l (181 - l) c (2 ^ l) 0 0).2 : ℝ)) / (SteinCert.D0 : ℝ) := by
        rw [le_div_iff₀ hD0_pos]; exact hle_z
      rw [mul_div_assoc, hpn] at h1
      have hco_eq : (625 : ℝ) * (40 : ℝ) ^ l *
          ∑ k ∈ range (181 - l + 1),
            (-1 : ℝ) ^ (l + k) * (25 : ℝ) ^ k /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) =
          co181 l * (8 : ℝ) ^ l := by
        unfold co181
        rw [show 181 - l + 1 = 182 - l by omega, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow5 : (625 : ℝ) * (40 : ℝ) ^ l * (25 : ℝ) ^ k = (5 : ℝ) ^ (l + 2 * k + 4) * (8 : ℝ) ^ l := by
          have : (625 : ℝ) = 5 ^ 4 := by norm_num
          have h40 : (40 : ℝ) ^ l = 5 ^ l * 8 ^ l := by rw [← mul_pow]; norm_num
          have h25 : (25 : ℝ) ^ k = 5 ^ (2 * k) := by rw [pow_mul]; norm_num
          rw [this, h40, h25, pow_add, pow_add]; ring
        calc (625 : ℝ) * (40 : ℝ) ^ l * ((-1 : ℝ) ^ (l + k) * (25 : ℝ) ^ k /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)))
            = ((-1 : ℝ) ^ (l + k) * ((625 : ℝ) * (40 : ℝ) ^ l * (25 : ℝ) ^ k)) /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) := by ring
          _ = ((-1 : ℝ) ^ (l + k) * ((5 : ℝ) ^ (l + 2 * k + 4) * (8 : ℝ) ^ l)) /
              ((Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) * (2 : ℝ) ^ k * ((l + 2 * k + 4 : ℕ) : ℝ)) := by
              rw [hpow5]
          _ = _ := by ring
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
      rw [div_le_iff₀ hS12_pos, ← hco_eq]
      linarith
    have hcNext : c * (181 - l) / (l + 1) = Nat.choose 181 (l + 1) := by
      rw [hc]
      have hsucc := Nat.choose_succ_right_eq 181 l
      have hpos : 0 < l + 1 := Nat.succ_pos l
      rw [← hsucc, Nat.mul_div_cancel _ hpos]
    have hrest := ih (l + 1) (c * (181 - l) / (l + 1)) hrest_ok (by simp at hlen; omega) hcNext u hu0 hu1
    rw [evalP_cons, add_div, mul_div_assoc, List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one]
    have hshift : u * ∑ j ∈ range rest.length, co181 (l + 1 + j) * (8 : ℝ) ^ (l + 1 + j) * u ^ j =
        ∑ j ∈ range rest.length, co181 (l + (j + 1)) * (8 : ℝ) ^ (l + (j + 1)) * u ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show l + 1 + j = l + (j + 1) by omega, pow_succ]; ring
    linarith [mul_le_mul_of_nonneg_left hrest hu0]

/-- `evalP hLo u / 10^{12} ≤ steinI 3 (8 u)` for every `u ∈ [0, 1]`. -/
theorem evalP_hLo_le_steinI3 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    evalP SteinCert.hLo u / (SteinCert.S12 : ℝ) ≤ steinI 3 (8 * u) := by
  have h1 := checkHLoAux_sound SteinCert.hLo 0 1 SteinCert.hLo_valid
    (by rw [SteinCert.hLo_length]) (by simp) u hu0 hu1
  rw [SteinCert.hLo_length] at h1
  have hrew : ∑ j ∈ range 182, co181 (0 + j) * (8 : ℝ) ^ (0 + j) * u ^ j =
      ∑ j ∈ range 182, co181 j * (8 * u) ^ j := by
    refine Finset.sum_congr rfl fun j _ => by rw [zero_add, mul_pow]; ring
  rw [hrew] at h1
  exact le_trans h1 (poly181_le_steinI3 (by linarith))

lemma evalEighthScaled_spec : ∀ L : List ℤ,
    (SteinCert.evalEighthScaled L : ℝ) = (8 : ℝ) ^ (L.length - 1) * evalP L (1 / 8) := by
  intro L
  induction L with
  | nil => simp [SteinCert.evalEighthScaled, evalP]
  | cons a rest ih =>
    have hstep : SteinCert.evalEighthScaled (a :: rest) =
        Int.add (Int.mul a (Int.ofNat (Nat.pow 8 rest.length))) (SteinCert.evalEighthScaled rest) := rfl
    rw [hstep, Int_add_eq, Int_mul_eq, Nat_pow_eq, Int.ofNat_eq_natCast]
    push_cast
    rw [ih, evalP_cons, List.length_cons, Nat.add_sub_cancel]
    rcases rest with _ | ⟨b, rest'⟩
    · simp [evalP]
    · simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ]; ring

lemma S12_pos_real : (0 : ℝ) < (SteinCert.S12 : ℝ) := by
  have h : 0 < SteinCert.S12 := by unfold SteinCert.S12; positivity
  exact Nat.cast_pos.mpr h

/-- **Certified lower bound `steinI 3 1 > 3 / 8`** (used by Lemma 3.2(2) and Claim 1). -/
theorem steinI_three_one_gt : (3 / 8 : ℝ) < steinI 3 1 := by
  have hpos := isPos_spec SteinCert.hLo_at_one_gt
  have hgt : (Nat.mul 3 (Nat.mul (Nat.pow 8 181) SteinCert.S12) : ℤ) <
      8 * SteinCert.evalEighthScaled SteinCert.hLo := by
    have h1 : (0 : ℤ) < 8 * SteinCert.evalEighthScaled SteinCert.hLo -
        (Nat.mul 3 (Nat.mul (Nat.pow 8 181) SteinCert.S12) : ℤ) := hpos
    omega
  have hreal_raw : ((Nat.mul 3 (Nat.mul (Nat.pow 8 181) SteinCert.S12) : ℕ) : ℝ) <
      ((8 * SteinCert.evalEighthScaled SteinCert.hLo : ℤ) : ℝ) := by
    have h := (Int.cast_lt (R := ℝ)).mpr hgt
    simpa only [Int.cast_natCast] using h
  rw [Nat_mul_eq, Nat_mul_eq, Nat_pow_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat,
    evalEighthScaled_spec, SteinCert.hLo_length] at hreal_raw
  have h181 : 182 - 1 = 181 := rfl
  rw [h181] at hreal_raw
  have h8 : (0 : ℝ) < (8 : ℝ) ^ 181 := pow_pos (by norm_num) 181
  have hS12 : (0 : ℝ) < (SteinCert.S12 : ℝ) := S12_pos_real
  have h3lt : 3 * (SteinCert.S12 : ℝ) < 8 * evalP SteinCert.hLo (1 / 8) := by
    have hmul : (8 : ℝ) ^ 181 * (3 * (SteinCert.S12 : ℝ)) < (8 : ℝ) ^ 181 * (8 * evalP SteinCert.hLo (1 / 8)) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul h8.le
  have hlt : (3 / 8 : ℝ) < evalP SteinCert.hLo (1 / 8) / (SteinCert.S12 : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) hS12]
    linarith
  have hle := evalP_hLo_le_steinI3 (u := 1 / 8) (by norm_num) (by norm_num)
  have h8e : (8 : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
  rw [h8e] at hle
  linarith

/-! ## Part 5: Soundness of All 5 Certified Stein-Kernel Minorants on `[0, ∞)` -/

/-- Real evaluation of a minorant `p(x) = (a - b x + c x² - d x⁴) / 10^{12}`. -/
noncomputable def minorantEval (m : MinorantData) (x : ℝ) : ℝ :=
  ((m.a12 : ℝ) - (m.b12 : ℝ) * x + (m.c12 : ℝ) * x ^ 2 - (m.d12 : ℝ) * x ^ 4) / (SteinCert.S12 : ℝ)

lemma allNonneg_spec {L : List ℤ} (h : SteinCert.allNonneg L = true) :
    ∀ a ∈ L, (0 : ℝ) ≤ (a : ℝ) := by
  induction L with
  | nil => intro _ ha; simp at ha
  | cons x xs ih =>
    have hstep : SteinCert.allNonneg (x :: xs) = (SteinCert.isNonneg x && SteinCert.allNonneg xs) := rfl
    rw [hstep, Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · cases a with
      | ofNat n => simp
      | negSucc n => simp [SteinCert.isNonneg] at h
    · exact ih h.2 a hmem

lemma length_subMinorant (m : MinorantData) :
    (SteinCert.subMinorant m SteinCert.hLo).length = 182 := by
  have hlen := SteinCert.hLo_length
  rcases h : SteinCert.hLo with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest⟩⟩⟩⟩⟩ <;>
    simp [h] at hlen
  simp [SteinCert.subMinorant, hlen]

lemma evalP_subMinorant (m : MinorantData) (u : ℝ) :
    evalP (SteinCert.subMinorant m SteinCert.hLo) u =
      evalP SteinCert.hLo u - (SteinCert.S12 : ℝ) * minorantEval m (8 * u) := by
  have hlen := SteinCert.hLo_length
  rcases h : SteinCert.hLo with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, rest⟩⟩⟩⟩⟩ <;>
    simp [h] at hlen
  unfold SteinCert.subMinorant minorantEval
  have hS12 : (SteinCert.S12 : ℝ) ≠ 0 := S12_pos_real.ne'
  rw [mul_div_cancel₀ _ hS12]
  simp only [evalP_cons, Int_add_eq, Int_sub_eq, Nat_mul_eq, Int.ofNat_eq_natCast]
  push_cast
  ring

lemma length_subL1 (L : List ℤ) : (SteinCert.subL1 L).length = L.length := by
  unfold SteinCert.subL1
  exact length_subL Int.add (fun x => x + x) 0 L

lemma rowEval_subL1 {n : ℕ} {L : List ℤ} (hL : L.length = n + 1) (w : ℝ) :
    rowEval n w (SteinCert.subL1 L) = (2 : ℝ) ^ n * rowEval n (w / 2) L :=
  rowEval_subL hL w

lemma rowEval_subR1 {n : ℕ} {L : List ℤ} (hL : L.length = n + 1) (w : ℝ) :
    rowEval n w (SteinCert.subR1 L) = (2 : ℝ) ^ n * rowEval n ((1 + w) / 2) L :=
  rowEval_subR hL w

lemma minorant_tail_nonpos {m : MinorantData} (htail : SteinCert.checkTail m = true)
    {x : ℝ} (hx8 : 8 < x) : minorantEval m x ≤ 0 := by
  unfold SteinCert.checkTail at htail
  simp only [Bool.and_eq_true, Nat.ble_eq] at htail
  have hc_le : (m.c12 : ℝ) ≤ 128 * (m.d12 : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr htail.1
    simpa only [Nat_mul_eq, Nat.cast_mul, Nat.cast_ofNat] using h
  have hp8 : (m.a12 : ℝ) + 64 * (m.c12 : ℝ) ≤ 8 * (m.b12 : ℝ) + 4096 * (m.d12 : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr htail.2
    simpa only [Nat_add_eq, Nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
  unfold minorantEval
  apply div_nonpos_of_nonpos_of_nonneg _ S12_pos_real.le
  have hx_sub : 0 ≤ x - 8 := by linarith
  have hx2_sub : 0 ≤ x ^ 2 - 64 := by nlinarith
  have hdiff : ((m.a12 : ℝ) - (m.b12 : ℝ) * x + (m.c12 : ℝ) * x ^ 2 - (m.d12 : ℝ) * x ^ 4) -
      ((m.a12 : ℝ) - (m.b12 : ℝ) * 8 + (m.c12 : ℝ) * 64 - (m.d12 : ℝ) * 4096) =
      -(m.b12 : ℝ) * (x - 8) + ((m.c12 : ℝ) - (m.d12 : ℝ) * (x ^ 2 + 64)) * (x ^ 2 - 64) := by ring
  have hterm1 : -(m.b12 : ℝ) * (x - 8) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m.b12]
  have hterm2 : ((m.c12 : ℝ) - (m.d12 : ℝ) * (x ^ 2 + 64)) * (x ^ 2 - 64) ≤ 0 := by
    have hcd : (m.c12 : ℝ) - (m.d12 : ℝ) * (x ^ 2 + 64) ≤ 0 := by
      have h128 : 128 ≤ x ^ 2 + 64 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) m.d12]
    exact mul_nonpos_of_nonpos_of_nonneg hcd hx2_sub
  linarith

/-- Soundness of the 4-leaf Bernstein check for a minorant `m` on ALL `x ≥ 0`. -/
theorem minorant_le_steinI3_of_check {m : MinorantData} (h : SteinCert.checkMinorant m = true)
    {x : ℝ} (hx : 0 ≤ x) : minorantEval m x ≤ steinI 3 x := by
  unfold SteinCert.checkMinorant at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨htail, hR⟩, hLR⟩, hLLR⟩, hLLL⟩ := h
  rcases le_or_gt x 8 with hx8 | hx8
  · -- Compact interval `x ∈ [0, 8]`: set `u = x / 8 ∈ [0, 1]`.
    set p := SteinCert.subMinorant m SteinCert.hLo
    have hp_len : p.length = 182 := length_subMinorant m
    set B := SteinCert.toBL1 p
    have hB_len : B.length = 182 := by
      dsimp [B, SteinCert.toBL1]; rw [length_toBL, hp_len]
    have hBL_len : (SteinCert.subL1 B).length = 182 := by rw [length_subL1, hB_len]
    have hBLL_len : (SteinCert.subL1 (SteinCert.subL1 B)).length = 182 := by rw [length_subL1, hBL_len]
    have hrow_eq : ∀ u : ℝ, rowEval 181 u B = evalP p u := fun u => by
      unfold rowEval
      dsimp [B, SteinCert.toBL1]
      exact hevG_toBL cast_hadd cast_hz hp_len u
    have heval_nn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ evalP p u := by
      intro u hu0 hu1
      rw [← hrow_eq u]
      rcases le_total u (1 / 2) with hu12 | hu12
      · rcases le_total u (1 / 4) with hu14 | hu14
        · rcases le_total u (1 / 8) with hu18 | hu18
          · -- Leaf `[0, 1/8]`: `w = 8 u ∈ [0, 1]`
            have hnn : 0 ≤ rowEval 181 (8 * u) (SteinCert.subL1 (SteinCert.subL1 (SteinCert.subL1 B))) :=
              hevG_nonneg (allNonneg_spec hLLL) 181 (by linarith) (by linarith)
            rw [rowEval_subL1 hBLL_len, rowEval_subL1 hBL_len, rowEval_subL1 hB_len] at hnn
            have hu_eq : 8 * u / 2 / 2 / 2 = u := by ring
            rw [hu_eq] at hnn
            exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
              (nonneg_of_mul_nonneg_right hnn (by positivity)) (by positivity)) (by positivity)
          · -- Leaf `[1/8, 1/4]`: `w = 8 u - 1 ∈ [0, 1]`
            have hnn : 0 ≤ rowEval 181 (8 * u - 1) (SteinCert.subR1 (SteinCert.subL1 (SteinCert.subL1 B))) :=
              hevG_nonneg (allNonneg_spec hLLR) 181 (by linarith) (by linarith)
            rw [rowEval_subR1 hBLL_len, rowEval_subL1 hBL_len, rowEval_subL1 hB_len] at hnn
            have hu_eq : (1 + (8 * u - 1)) / 2 / 2 / 2 = u := by ring
            rw [hu_eq] at hnn
            exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
              (nonneg_of_mul_nonneg_right hnn (by positivity)) (by positivity)) (by positivity)
        · -- Leaf `[1/4, 1/2]`: `w = 4 u - 1 ∈ [0, 1]`
          have hnn : 0 ≤ rowEval 181 (4 * u - 1) (SteinCert.subR1 (SteinCert.subL1 B)) :=
            hevG_nonneg (allNonneg_spec hLR) 181 (by linarith) (by linarith)
          rw [rowEval_subR1 hBL_len, rowEval_subL1 hB_len] at hnn
          have hu_eq : (1 + (4 * u - 1)) / 2 / 2 = u := by ring
          rw [hu_eq] at hnn
          exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hnn (by positivity)) (by positivity)
      · -- Leaf `[1/2, 1]`: `w = 2 u - 1 ∈ [0, 1]`
        have hnn : 0 ≤ rowEval 181 (2 * u - 1) (SteinCert.subR1 B) :=
          hevG_nonneg (allNonneg_spec hR) 181 (by linarith) (by linarith)
        rw [rowEval_subR1 hB_len] at hnn
        have hu_eq : (1 + (2 * u - 1)) / 2 = u := by ring
        rw [hu_eq] at hnn
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
    set u : ℝ := x / 8
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hnn := heval_nn u hu0 hu1
    dsimp [p] at hnn
    rw [evalP_subMinorant, show 8 * u = x by dsimp [u]; ring] at hnn
    have hle1 : minorantEval m x ≤ evalP SteinCert.hLo u / (SteinCert.S12 : ℝ) := by
      rw [le_div_iff₀ S12_pos_real]; linarith
    have hle2 := evalP_hLo_le_steinI3 hu0 hu1
    rw [show 8 * u = x by dsimp [u]; ring] at hle2
    exact le_trans hle1 hle2
  · exact le_trans (minorant_tail_nonpos htail hx8) (steinI_nonneg 3 x)

/-- Indexed family of the 5 certified Stein-kernel minorants. -/
def minorantOfFin : Fin 5 → MinorantData
  | ⟨0, _⟩ => SteinCert.minorant0
  | ⟨1, _⟩ => SteinCert.minorant1
  | ⟨2, _⟩ => SteinCert.minorant2
  | ⟨3, _⟩ => SteinCert.minorant3
  | ⟨4, _⟩ => SteinCert.minorant4

/-- **Certified Global Minorant Theorem**: for every `j : Fin 5` and every `x ≥ 0`,
`minorantEval (minorantOfFin j) x ≤ steinI 3 x`. -/
theorem minorant_le_steinI3 (j : Fin 5) {x : ℝ} (hx : 0 ≤ x) :
    minorantEval (minorantOfFin j) x ≤ steinI 3 x := by
  fin_cases j
  · exact minorant_le_steinI3_of_check SteinCert.minorant0_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant1_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant2_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant3_ok hx
  · exact minorant_le_steinI3_of_check SteinCert.minorant4_ok hx

end YuQ9.Base97.Stein
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Ball96Ext`: Transcendental 96-Bit Ball Arithmetic (Computational Core)

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` only — **ZERO Mathlib imports**) so every
computational certificate using `decide +kernel` runs at full GMP speed.

Extends `YuHalf.Cert.B` with proved-sound operations (soundness proofs in
`YuQ9/Cert/Ball96ExtSound.lean`):
* `B.powNat`, `B.scalePow2`: exact/outward natural powers and `2^k` (`k : Int`) bit-shifts.
* High-precision (~88–92 bit) pre-evaluated constants verified by `decide +kernel`:
  `B.ln2Ball` (`2 · artanh(1/3)`), `B.piBall` (Machin's `16 · arctan(1/5) - 4 · arctan(1/239)`),
  `B.halfPiBall`, `B.twoPiBall`, `B.sqrt2Ball`, `B.sqrtPiBall`, `B.invSqrtPiBall`,
  `B.sqrt2DivPiBall`.
* `B.exp`: `Real.exp x` on `(-∞, 69]` (covering `[-64, 64]` with ~88-bit precision via
  `x = k · ln 2 + r`, `|r| ≤ 1/2`, degree-24 Taylor Horner + `2^k` shift, and `[0, 2⁻⁹⁵]` for
  `x ≤ -67`), using endpoint monotonicity for zero wrapping on intervals.
* `B.log`: `Real.log x` on `(0, ∞)` via power-of-2 reduction `x = m · 2^k` (`m ∈ [3/4, 3/2]`)
  and 22-term `artanh` series on `|u| ≤ 1/5`, using endpoint monotonicity for zero wrapping.
* `B.sin`, `B.cos`, `B.cos2pi`: `π/2` quadrant reduction + degree-34/35 alternating Taylor
  series on `|r| ≤ 2`, clamped to `[-1, 1]` (safe on arbitrary wide balls).
* `B.rpow`: `x ^ y = exp (y * log x)` for strictly positive `x`.
* `B.h2Ball`: binary entropy `h2 p = -(p ln p + (1 - p) ln(1 - p))` on `[0, 1]` using
  unimodality at `1/2` and exact boundary handling at `0, 1/2, 1`.
* `B.erfc`, `B.erf`, `B.Phi`, `B.PhiNeg`: complementary error function and standard Gaussian CDF
  across all `ℝ` via endpoint monotonicity, symmetry, Taylor series (`N = 48 / 64 / 96` on
  `[0, 2]`, `(2, 3]`, `(3, 4.5]`), alternating asymptotic bracket `[S₁₆, S₁₇]` on `(4.5, 9]`,
  and `[0, 2⁻⁹⁵]` tail on `(9, ∞)`.
-/

namespace YuHalf.Cert
namespace B

/-! ## Utility Constants & Basic Operations -/

/-- Exact `[-1, 1]`. -/
def unitSym : B := ⟨cO, cS, true⟩

/-- Exact `[0, 1]` (`mid = 1/2`, `rad = 1/2`). -/
def unitPos : B := ⟨Nat.add cO (Nat.shiftRight cS 1), Nat.shiftRight cS 1, true⟩

/-- Exact `-1`. -/
def negOne : B := ⟨Nat.sub cO cS, 0, true⟩

/-- Exact `-2`. -/
def negTwo : B := ⟨Nat.sub cO (Nat.shiftLeft cS 1), 0, true⟩

/-- Exact `-1/2`. -/
def negHalf : B := ⟨Nat.sub cO (Nat.shiftRight cS 1), 0, true⟩

/-- Exact `9/2`. -/
def nineHalves : B := ⟨Nat.add cO (Nat.add (Nat.shiftLeft cS 2) (Nat.shiftRight cS 1)), 0, true⟩

/-- Exact `9`. -/
def nine : B := ⟨Nat.add cO (Nat.mul 9 cS), 0, true⟩

/-- Exact `-67`. -/
def neg67 : B := ⟨Nat.sub cO (Nat.mul 67 cS), 0, true⟩

/-- Structural natural power `x ^ n` (propagates `a.ok`). -/
def powNat (a : B) : Nat → B
  | 0 => ⟨Nat.add cO cS, 0, a.ok⟩
  | 1 => a
  | n + 1 => B.withStrict (powNat a n) fun p => B.mul p a

/-- Exact/outward scaling by `2 ^ k` (`k : Int`), sound for all `a : B` and `k : Int`. -/
def scalePow2 (a : B) (k : Int) : B :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  match k with
  | Int.ofNat n =>
    let pS := Nat.shiftLeft mPos n
    let nS := Nat.shiftLeft mNeg n
    let M' := Nat.sub (Nat.add cO pS) nS
    let R' := Nat.add (Nat.shiftLeft a.R n) (Nat.sub nS (Nat.add cO pS))
    ⟨M', R', a.ok⟩
  | Int.negSucc n =>
    let s := Nat.add n 1
    let pS := Nat.shiftRight mPos s
    let nS := Nat.shiftRight mNeg s
    let M' := Nat.sub (Nat.add cO pS) nS
    let R' := Nat.add (Nat.add (Nat.shiftRight a.R s) 2) (Nat.sub nS (Nat.add cO pS))
    ⟨M', R', a.ok⟩

/-! ## Pre-Evaluated Rational Coefficient Tables (Kernel-Verified) -/

/-- Pre-evaluated `B.ofRat 1 (k + 1)` for `k = 0..24`. -/
def invNatB : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
  | 1  => ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
  | 2  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 3  => ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
  | 4  => ⟨6277101735386680763835789423223512048605208311982743302963, 1, true⟩
  | 5  => ⟨6277101735386680763835789423220871109854732834062958504618, 1, true⟩
  | 6  => ⟨6277101735386680763835789423218984725032964635548826505801, 1, true⟩
  | 7  => ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
  | 8  => ⟨6277101735386680763835789423216469545270607037529983840711, 1, true⟩
  | 9  => ⟨6277101735386680763835789423215589232353781878223388907929, 1, true⟩
  | 10 => ⟨6277101735386680763835789423214868976330924929699811235653, 1, true⟩
  | 11 => ⟨6277101735386680763835789423214268762978544139263496508757, 1, true⟩
  | 12 => ⟨6277101735386680763835789423213760890141914239663537893691, 1, true⟩
  | 13 => ⟨6277101735386680763835789423213325570567660040006430509348, 1, true⟩
  | 14 => ⟨6277101735386680763835789423212948293603306400303604109585, 1, true⟩
  | 15 => ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
  | 16 => ⟨6277101735386680763835789423212326896250253346675419451151, 1, true⟩
  | 17 => ⟨6277101735386680763835789423212067980686481240997009176803, 1, true⟩
  | 18 => ⟨6277101735386680763835789423211836319392579883284747352387, 1, true⟩
  | 19 => ⟨6277101735386680763835789423211627824228068661343711710412, 1, true⟩
  | 20 => ⟨6277101735386680763835789423211439185745891841492298510531, 1, true⟩
  | 21 => ⟨6277101735386680763835789423211267696216640187081922874274, 1, true⟩
  | 22 => ⟨6277101735386680763835789423211111118820366937402884249867, 1, true⟩
  | 23 => ⟨6277101735386680763835789423210967589540449791863765510826, 1, true⟩
  | 24 => ⟨6277101735386680763835789423210835542602926017967776270909, 1, true⟩
  | k  => B.ofRat 1 (Nat.add k 1)

private theorem invNatB_fin : ∀ kf : Fin 25,
    invNatB kf.val = B.ofRat 1 (Nat.add kf.val 1) := by
  decide +kernel

theorem invNatB_eq (k : Nat) : invNatB k = B.ofRat 1 (Nat.add k 1) := by
  by_cases h : k < 25
  · exact invNatB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 25 := ⟨k - 25, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat 1 (2 * k + 1)` for `k = 0..31`. -/
def invOddB : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
  | 1  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 2  => ⟨6277101735386680763835789423223512048605208311982743302963, 1, true⟩
  | 3  => ⟨6277101735386680763835789423218984725032964635548826505801, 1, true⟩
  | 4  => ⟨6277101735386680763835789423216469545270607037529983840711, 1, true⟩
  | 5  => ⟨6277101735386680763835789423214868976330924929699811235653, 1, true⟩
  | 6  => ⟨6277101735386680763835789423213760890141914239663537893691, 1, true⟩
  | 7  => ⟨6277101735386680763835789423212948293603306400303604109585, 1, true⟩
  | 8  => ⟨6277101735386680763835789423212326896250253346675419451151, 1, true⟩
  | 9  => ⟨6277101735386680763835789423211836319392579883284747352387, 1, true⟩
  | 10 => ⟨6277101735386680763835789423211439185745891841492298510531, 1, true⟩
  | 11 => ⟨6277101735386680763835789423211111118820366937402884249867, 1, true⟩
  | 12 => ⟨6277101735386680763835789423210835542602926017967776270909, 1, true⟩
  | 13 => ⟨6277101735386680763835789423210600792491772642152684288834, 1, true⟩
  | 14 => ⟨6277101735386680763835789423210398421706295594036225683597, 1, true⟩
  | 15 => ⟨6277101735386680763835789423210222163280234939225116575810, 1, true⟩
  | 16 => ⟨6277101735386680763835789423210067269511878606209293420481, 1, true⟩
  | 17 => ⟨6277101735386680763835789423209930077888477282680992911477, 1, true⟩
  | 18 => ⟨6277101735386680763835789423209807717791930156290887052094, 1, true⟩
  | 19 => ⟨6277101735386680763835789423209697907448875042863868973161, 1, true⟩
  | 20 => ⟨6277101735386680763835789423209598810310020428307779487294, 1, true⟩
  | 21 => ⟨6277101735386680763835789423209508931509663917431326232671, 1, true⟩
  | 22 => ⟨6277101735386680763835789423209427041936005763077224378459, 1, true⟩
  | 23 => ⟨6277101735386680763835789423209352121687765323987301405456, 1, true⟩
  | 24 => ⟨6277101735386680763835789423209283317378156757476147654739, 1, true⟩
  | 25 => ⟨6277101735386680763835789423209219909484988078534496158981, 1, true⟩
  | 26 => ⟨6277101735386680763835789423209161287093190620645044776109, 1, true⟩
  | 27 => ⟨6277101735386680763835789423209106928148069341511189857447, 1, true⟩
  | 28 => ⟨6277101735386680763835789423209056383865763590737605459393, 1, true⟩
  | 29 => ⟨6277101735386680763835789423209009266314461619677484410359, 1, true⟩
  | 30 => ⟨6277101735386680763835789423208965238438654859834420479294, 1, true⟩
  | 31 => ⟨6277101735386680763835789423208924005983534243473455845441, 1, true⟩
  | k  => B.ofRat 1 (Nat.add (Nat.mul 2 k) 1)

private theorem invOddB_fin : ∀ kf : Fin 32,
    invOddB kf.val = B.ofRat 1 (Nat.add (Nat.mul 2 kf.val) 1) := by
  decide +kernel

theorem invOddB_eq (k : Nat) : invOddB k = B.ofRat 1 (Nat.add (Nat.mul 2 k) 1) := by
  by_cases h : k < 32
  · exact invOddB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 32 := ⟨k - 32, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat 1 ((2 * k + 1) * (2 * k + 2))` for `k = 0..17`. -/
def cosRatioB : Nat → B
  | 0  => ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
  | 1  => ⟨6277101735386680763835789423214268762978544139263496508757, 1, true⟩
  | 2  => ⟨6277101735386680763835789423210307354852830922383819311240, 1, true⟩
  | 3  => ⟨6277101735386680763835789423209081204718681593349633512009, 1, true⟩
  | 4  => ⟨6277101735386680763835789423208546729019180603770629445677, 1, true⟩
  | 5  => ⟨6277101735386680763835789423208266629454736234900349239792, 1, true⟩
  | 6  => ⟨6277101735386680763835789423208101735676609644121141897238, 1, true⟩
  | 7  => ⟨6277101735386680763835789423207996533446164879204007612689, 1, true⟩
  | 8  => ⟨6277101735386680763835789423207925331666127550142444787243, 1, true⟩
  | 9  => ⟨6277101735386680763835789423207874911266866666405070154870, 1, true⟩
  | 10 => ⟨6277101735386680763835789423207837905631607098874410149152, 1, true⟩
  | 11 => ⟨6277101735386680763835789423207809945382272590003153251936, 1, true⟩
  | 12 => ⟨6277101735386680763835789423207788305583146620368024580511, 1, true⟩
  | 13 => ⟨6277101735386680763835789423207771215259120344381486290608, 1, true⟩
  | 14 => ⟨6277101735386680763835789423207757482955820116116440885252, 1, true⟩
  | 15 => ⟨6277101735386680763835789423207746283201664178675318327362, 1, true⟩
  | 16 => ⟨6277101735386680763835789423207737029437929655103600951354, 1, true⟩
  | 17 => ⟨6277101735386680763835789423207729295596414384414505579523, 1, true⟩
  | k  => B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 2))

private theorem cosRatioB_fin : ∀ kf : Fin 18,
    cosRatioB kf.val =
      B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 kf.val) 1) (Nat.add (Nat.mul 2 kf.val) 2)) := by
  decide +kernel

theorem cosRatioB_eq (k : Nat) :
    cosRatioB k = B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 2)) := by
  by_cases h : k < 18
  · exact cosRatioB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 18 := ⟨k - 18, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat 1 ((2 * k + 2) * (2 * k + 3))` for `k = 0..17`. -/
def sinRatioB : Nat → B
  | 0  => ⟨6277101735386680763835789423220871109854732834062958504618, 1, true⟩
  | 1  => ⟨6277101735386680763835789423211627824228068661343711710412, 1, true⟩
  | 2  => ⟨6277101735386680763835789423209552800924123642978166511713, 1, true⟩
  | 3  => ⟨6277101735386680763835789423208766807248386893597278178872, 1, true⟩
  | 4  => ⟨6277101735386680763835789423208386672125212392987612185171, 1, true⟩
  | 5  => ⟨6277101735386680763835789423208174288938985344063993127962, 1, true⟩
  | 6  => ⟨6277101735386680763835789423208043693066709084166860912659, 1, true⟩
  | 7  => ⟨6277101735386680763835789423207957696111599063352246071536, 1, true⟩
  | 8  => ⟨6277101735386680763835789423207898077396256802176296337312, 1, true⟩
  | 9  => ⟨6277101735386680763835789423207855054584532264315447712777, 1, true⟩
  | 10 => ⟨6277101735386680763835789423207822993498628694143073137303, 1, true⟩
  | 11 => ⟨6277101735386680763835789423207798463039879218360023752813, 1, true⟩
  | 12 => ⟨6277101735386680763835789423207779276732717644375136427355, 1, true⟩
  | 13 => ⟨6277101735386680763835789423207763987731067592663041340421, 1, true⟩
  | 14 => ⟨6277101735386680763835789423207751607674951427622737248326, 1, true⟩
  | 15 => ⟨6277101735386680763835789423207741442771403043268573853758, 1, true⟩
  | 16 => ⟨6277101735386680763835789423207732994390182557352768583442, 1, true⟩
  | 17 => ⟨6277101735386680763835789423207725896704843630903669305651, 1, true⟩
  | k  => B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 2) (Nat.add (Nat.mul 2 k) 3))

private theorem sinRatioB_fin : ∀ kf : Fin 18,
    sinRatioB kf.val =
      B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 kf.val) 2) (Nat.add (Nat.mul 2 kf.val) 3)) := by
  decide +kernel

theorem sinRatioB_eq (k : Nat) :
    sinRatioB k = B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 2) (Nat.add (Nat.mul 2 k) 3)) := by
  by_cases h : k < 18
  · exact sinRatioB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 18 := ⟨k - 18, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat (2 * m - 1) ((2 * m + 1) * m)` for `m = k + 1`, `k = 0..95`. -/
def erfRatioExtB : Nat → B
  | 0  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 1  => ⟨6277101735386680763835789423231434864856634745742097697996, 1, true⟩
  | 2  => ⟨6277101735386680763835789423226530264320037429605354501071, 1, true⟩
  | 3  => ⟨6277101735386680763835789423223071892146795732329445836572, 1, true⟩
  | 4  => ⟨6277101735386680763835789423220631024513780517888432613860, 1, true⟩
  | 5  => ⟨6277101735386680763835789423218839618508213235663124044353, 1, true⟩
  | 6  => ⟨6277101735386680763835789423217475617175550076737520906747, 1, true⟩
  | 7  => ⟨6277101735386680763835789423216404816379664011110381272124, 1, true⟩
  | 8  => ⟨6277101735386680763835789423215542900095001606680936543046, 1, true⟩
  | 9  => ⟨6277101735386680763835789423214834678425074598817736108402, 1, true⟩
  | 10 => ⟨6277101735386680763835789423214242666745831930983656738022, 1, true⟩
  | 11 => ⟨6277101735386680763835789423213740575228449043679539549088, 1, true⟩
  | 12 => ⟨6277101735386680763835789423213309447620465440019130235854, 1, true⟩
  | 13 => ⟨6277101735386680763835789423212935284052811447210403199248, 1, true⟩
  | 14 => ⟨6277101735386680763835789423212607527312922467668793167863, 1, true⟩
  | 15 => ⟨6277101735386680763835789423212318069583306570345473646343, 1, true⟩
  | 16 => ⟨6277101735386680763835789423212060583098944895120483168965, 1, true⟩
  | 17 => ⟨6277101735386680763835789423211830058276528495238470005781, 1, true⟩
  | 18 => ⟨6277101735386680763835789423211622478198209399242659514464, 1, true⟩
  | 19 => ⟨6277101735386680763835789423211434584807302162959337212972, 1, true⟩
  | 20 => ⟨6277101735386680763835789423211263708088052939304937394361, 1, true⟩
  | 21 => ⟨6277101735386680763835789423211107639322671976298905613769, 1, true⟩
  | 22 => ⟨6277101735386680763835789423210964535725983469618252346166, 1, true⟩
  | 23 => ⟨6277101735386680763835789423210832847767466349112756082339, 1, true⟩
  | 24 => ⟨6277101735386680763835789423210711263132315407242139339222, 1, true⟩
  | 25 => ⟨6277101735386680763835789423210598663045916751588323875354, 1, true⟩
  | 26 => ⟨6277101735386680763835789423210494087895793834964006115163, 1, true⟩
  | 27 => ⟨6277101735386680763835789423210396709923335731787120300658, 1, true⟩
  | 28 => ⟨6277101735386680763835789423210305811346839995745642932048, 1, true⟩
  | 29 => ⟨6277101735386680763835789423210220766697077628025793580147, 1, true⟩
  | 30 => ⟨6277101735386680763835789423210141028449191145740637780161, 1, true⟩
  | 31 => ⟨6277101735386680763835789423210066115255431720073838969084, 1, true⟩
  | 32 => ⟨6277101735386680763835789423209995602245922690933315542643, 1, true⟩
  | 33 => ⟨6277101735386680763835789423209929112985755150610141693063, 1, true⟩
  | 34 => ⟨6277101735386680763835789423209866312767741456252346196024, 1, true⟩
  | 35 => ⟨6277101735386680763835789423209806902989156345517741370001, 1, true⟩
  | 36 => ⟨6277101735386680763835789423209750616413541497308837651048, 1, true⟩
  | 37 => ⟨6277101735386680763835789423209697213159282930902693363297, 1, true⟩
  | 38 => ⟨6277101735386680763835789423209646477288203660625898480496, 1, true⟩
  | 39 => ⟨6277101735386680763835789423209598213892055099609062282055, 1, true⟩
  | 40 => ⟨6277101735386680763835789423209552246594173079299496475863, 1, true⟩
  | 41 => ⟨6277101735386680763835789423209508415398905567719010464682, 1, true⟩
  | 42 => ⟨6277101735386680763835789423209466574833633837592997687389, 1, true⟩
  | 43 => ⟨6277101735386680763835789423209426592337988998440193431098, 1, true⟩
  | 44 => ⟨6277101735386680763835789423209388346862738723107703722073, 1, true⟩
  | 45 => ⟨6277101735386680763835789423209351727647189024342719061629, 1, true⟩
  | 46 => ⟨6277101735386680763835789423209316633149125115997337891928, 1, true⟩
  | 47 => ⟨6277101735386680763835789423209282970105545975407201754150, 1, true⟩
  | 48 => ⟨6277101735386680763835789423209250652705918347112266581166, 1, true⟩
  | 49 => ⟨6277101735386680763835789423209219601862536072072303988358, 1, true⟩
  | 50 => ⟨6277101735386680763835789423209189744564936959426331855173, 1, true⟩
  | 51 => ⟨6277101735386680763835789423209161013307294863286769865805, 1, true⟩
  | 52 => ⟨6277101735386680763835789423209133345579343234174371687077, 1, true⟩
  | 53 => ⟨6277101735386680763835789423209106683412757463513050687324, 1, true⟩
  | 54 => ⟨6277101735386680763835789423209080972976074496519349220608, 1, true⟩
  | 55 => ⟨6277101735386680763835789423209056164212197944696791051847, 1, true⟩
  | 56 => ⟨6277101735386680763835789423209032210513356492541543355975, 1, true⟩
  | 57 => ⟨6277101735386680763835789423209009068429078167544384874565, 1, true⟩
  | 58 => ⟨6277101735386680763835789423208986697403333784799947437292, 1, true⟩
  | 59 => ⟨6277101735386680763835789423208965059537506609226242740181, 1, true⟩
  | 60 => ⟨6277101735386680763835789423208944119376276007551975179028, 1, true⟩
  | 61 => ⟨6277101735386680763835789423208923843713872155886486887849, 1, true⟩
  | 62 => ⟨6277101735386680763835789423208904201418476309630787792959, 1, true⟩
  | 63 => ⟨6277101735386680763835789423208885163272814694812191015039, 1, true⟩
  | 64 => ⟨6277101735386680763835789423208866701829230382755234415373, 1, true⟩
  | 65 => ⟨6277101735386680763835789423208848791277722114346098110240, 1, true⟩
  | 66 => ⟨6277101735386680763835789423208831407325616600561319349313, 1, true⟩
  | 67 => ⟨6277101735386680763835789423208814527087695256140196860823, 1, true⟩
  | 68 => ⟨6277101735386680763835789423208798128985730922959531908495, 1, true⟩
  | 69 => ⟨6277101735386680763835789423208782192656507698053244503685, 1, true⟩
  | 70 => ⟨6277101735386680763835789423208766698867499862035263676394, 1, true⟩
  | 71 => ⟨6277101735386680763835789423208751629439476114988543783480, 1, true⟩
  | 72 => ⟨6277101735386680763835789423208736967175374578650136821422, 1, true⟩
  | 73 => ⟨6277101735386680763835789423208722695794863775465871168138, 1, true⟩
  | 74 => ⟨6277101735386680763835789423208708799874066295351578711447, 1, true⟩
  | 75 => ⟨6277101735386680763835789423208695264789976180186138497803, 1, true⟩
  | 76 => ⟨6277101735386680763835789423208682076669149113810646345690, 1, true⟩
  | 77 => ⟨6277101735386680763835789423208669222340287093355672542644, 1, true⟩
  | 78 => ⟨6277101735386680763835789423208656689290377059064956923548, 1, true⟩
  | 79 => ⟨6277101735386680763835789423208644465624076564780600777500, 1, true⟩
  | 80 => ⟨6277101735386680763835789423208632540026069491146800594544, 1, true⟩
  | 81 => ⟨6277101735386680763835789423208620901726141481938369151765, 1, true⟩
  | 82 => ⟨6277101735386680763835789423208609540466748606263539220478, 1, true⟩
  | 83 => ⟨6277101735386680763835789423208598446472874051422200322962, 1, true⟩
  | 84 => ⟨6277101735386680763835789423208587610423986725719852120574, 1, true⟩
  | 85 => ⟨6277101735386680763835789423208577023427932753358274062264, 1, true⟩
  | 86 => ⟨6277101735386680763835789423208566676996606198513537508193, 1, true⟩
  | 87 => ⟨6277101735386680763835789423208556563023259159094162285835, 1, true⟩
  | 88 => ⟨6277101735386680763835789423208546673761323794709094915834, 1, true⟩
  | 89 => ⟨6277101735386680763835789423208537001804630049524147733713, 1, true⟩
  | 90 => ⟨6277101735386680763835789423208527540068912932310334366076, 1, true⟩
  | 91 => ⟨6277101735386680763835789423208518281774512340690804110011, 1, true⟩
  | 92 => ⟨6277101735386680763835789423208509220430176668226601681593, 1, true⟩
  | 93 => ⟨6277101735386680763835789423208500349817888903381629510009, 1, true⟩
  | 94 => ⟨6277101735386680763835789423208491663978640699895568258093, 1, true⟩
  | 95 => ⟨6277101735386680763835789423208483157199086040776662259793, 1, true⟩
  | k  =>
    let m := Nat.add k 1
    B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m)

private theorem erfRatioExtB_fin : ∀ kf : Fin 96,
    erfRatioExtB kf.val =
      let m := Nat.add kf.val 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  decide +kernel

theorem erfRatioExtB_eq (k : Nat) :
    erfRatioExtB k =
      let m := Nat.add k 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  by_cases h : k < 96
  · exact erfRatioExtB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 96 := ⟨k - 96, by omega⟩
    rfl

/-! ## Odd-Denominator Horner (`artanh` & `arctan`) and High-Precision Constants -/

/-- Backward Horner loop for `∑_{j=0}^{k-1} w^j / (2*j + 1)` starting from `acc = B.zero`. -/
def oddSeriesHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.add (invOddB k) (B.mul w acc)) fun nxt => oddSeriesHorner w k nxt

/-- Certified `Real.log 2 = 2 · artanh(1/3)` via 32-term series (`R` padded by `1 > 2⁻¹⁰⁵ · 2⁹⁶`). -/
def ln2Raw : B :=
  let u := B.ofRat 1 3
  let w := B.ofRat 1 9
  let s := oddSeriesHorner w 32 B.zero
  let v := B.scalePow2 (B.mul u s) 1
  ⟨v.M, Nat.add v.R 1, v.ok⟩

/-- Certified `Real.arctan (1 / 5)` via 22-term alternating series (`|err| ≤ 5⁻⁴⁵/45 < 2⁻⁹⁶`). -/
def atanInv5Raw : B :=
  let u := B.ofRat 1 5
  let nw := B.ofRat (-1) 25
  let s := oddSeriesHorner nw 22 B.zero
  let v := B.mul u s
  ⟨v.M, Nat.add v.R 1, v.ok⟩

/-- Certified `Real.arctan (1 / 239)` via 7-term alternating series (`|err| ≤ 239⁻¹⁵/15 < 2⁻⁹⁶`). -/
def atanInv239Raw : B :=
  let u := B.ofRat 1 239
  let nw := B.ofRat (-1) 57121
  let s := oddSeriesHorner nw 7 B.zero
  let v := B.mul u s
  ⟨v.M, Nat.add v.R 1, v.ok⟩

/-- Certified `Real.pi = 16 · arctan(1/5) - 4 · arctan(1/239)` (~89-bit accuracy). -/
def piRaw : B :=
  B.sub (B.scalePow2 atanInv5Raw 4) (B.scalePow2 atanInv239Raw 2)

/-- Raw derived constants. -/
def halfPiRaw     : B := B.scalePow2 piRaw (-1)
def twoPiRaw      : B := B.scalePow2 piRaw 1
def sqrt2Raw      : B := B.sqrt B.two
def sqrtPiRaw     : B := B.sqrt piRaw
def invSqrtPiRaw  : B := B.inv sqrtPiRaw
def sqrt2DivPiRaw : B := B.sqrt (B.div B.two piRaw)

/-- Pre-evaluated high-precision constants (verified equal to their raw definitions by `decide +kernel`). -/
def ln2Ball        : B := ⟨6277101735386680763835789423262583193570062917815175984024, 5, true⟩
def piBall         : B := ⟨6277101735386680763835789423456569029414586529694556457512, 60, true⟩
def halfPiBall     : B := ⟨6277101735386680763835789423332117722758470987079295485204, 32, true⟩
def twoPiBall      : B := ⟨6277101735386680763835789423705471642726817614925078402128, 120, true⟩
def sqrt2Ball      : B := ⟨6277101735386680763835789423319711958051927724301498389350, 2, true⟩
def sqrtPiBall     : B := ⟨6277101735386680763835789423348094677850931320519461458443, 19, true⟩
def invSqrtPiBall  : B := ⟨6277101735386680763835789423252366120116532196763239746176, 9, true⟩
def sqrt2DivPiBall : B := ⟨6277101735386680763835789423270881343753267286081275552385, 13, true⟩

theorem ln2Ball_eq        : ln2Ball = ln2Raw               := by decide +kernel
theorem piBall_eq         : piBall = piRaw                 := by decide +kernel
theorem halfPiBall_eq     : halfPiBall = halfPiRaw         := by decide +kernel
theorem twoPiBall_eq      : twoPiBall = twoPiRaw           := by decide +kernel
theorem sqrt2Ball_eq      : sqrt2Ball = sqrt2Raw           := by decide +kernel
theorem sqrtPiBall_eq     : sqrtPiBall = sqrtPiRaw         := by decide +kernel
theorem invSqrtPiBall_eq  : invSqrtPiBall = invSqrtPiRaw   := by decide +kernel
theorem sqrt2DivPiBall_eq : sqrt2DivPiBall = sqrt2DivPiRaw := by decide +kernel

/-! ## Exponential `exp` on `(-∞, 69]` (covering `[-64, 64]`) -/

/-- Backward Horner loop for `∑_{j=0}^{k} r^j / j!` starting from `acc = B.one`. -/
def expHorner (r : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.add B.one (B.mul (B.mul r (invNatB k)) acc)) fun nxt =>
      expHorner r k nxt

/-- Certified `Real.exp r` for `r ∈ [-1/2, 1/2]` via degree-24 Taylor polynomial (`R += 1`). -/
def expSmall (r : B) : B :=
  let okDom := band (B.le negHalf r) (B.le r B.half)
  let poly := expHorner r 24 B.one
  ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩

/-- Untrusted integer hint `k ≈ round(a.mid / ln 2)` clamped to `[-100, 100]` (`2³² / ln 2 ≈ 6196328019`). -/
def expHintK (a : B) : Int :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  let invLn2_32 : Nat := 6196328019
  let half64 : Nat := Nat.shiftLeft 1 63
  bsel (Nat.beq mNeg 0)
    (let q := Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mPos 64) invLn2_32) half64) 64
     Int.ofNat (natMin q 100))
    (let q := Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mNeg 64) invLn2_32) half64) 64
     Int.negOfNat (natMin q 100))

/-- Point/narrow-ball enclosure of `Real.exp x` via `x = k · ln 2 + r` (or `[0, 2⁻⁹⁵]` for `x ≤ -67`). -/
def expPt (p : B) : B :=
  bsel (B.le p neg67)
    (B.fromNonnegBounds 0 1 p.ok)
    (let k := expHintK p
     let r := B.sub p (B.mul (B.ofInt k) ln2Ball)
     B.scalePow2 (expSmall r) k)

/-- Monotone endpoint enclosure of `Real.exp x` for arbitrary balls `a ⊆ (-∞, 69]`. -/
def exp (a : B) : B :=
  bsel (Nat.beq a.R 0) (expPt a)
    (B.withStrict (expPt a.lowerBall) fun lo =>
     B.withStrict (expPt a.upperBall) fun hi =>
     B.hull lo hi)

/-! ## Natural Logarithm `log` on `(0, ∞)` -/

/-- Untrusted bit length `⌊log₂ X⌋` for `X > 0` up to `2⁵¹²`. -/
def bitLenNat (X : Nat) : Nat :=
  let s8 := bsel (Nat.blt (Nat.shiftRight X 256) 1) 0 256
  let X8 := Nat.shiftRight X s8
  let s7 := bsel (Nat.blt (Nat.shiftRight X8 128) 1) 0 128
  let X7 := Nat.shiftRight X8 s7
  let s6 := bsel (Nat.blt (Nat.shiftRight X7 64) 1) 0 64
  let X6 := Nat.shiftRight X7 s6
  let s5 := bsel (Nat.blt (Nat.shiftRight X6 32) 1) 0 32
  let X5 := Nat.shiftRight X6 s5
  let s4 := bsel (Nat.blt (Nat.shiftRight X5 16) 1) 0 16
  let X4 := Nat.shiftRight X5 s4
  let s3 := bsel (Nat.blt (Nat.shiftRight X4 8) 1) 0 8
  let X3 := Nat.shiftRight X4 s3
  let s2 := bsel (Nat.blt (Nat.shiftRight X3 4) 1) 0 4
  let X2 := Nat.shiftRight X3 s2
  let s1 := bsel (Nat.blt (Nat.shiftRight X2 2) 1) 0 2
  let X1 := Nat.shiftRight X2 s1
  let s0 := bsel (Nat.blt (Nat.shiftRight X1 1) 1) 0 1
  Nat.add s8 (Nat.add s7 (Nat.add s6 (Nat.add s5 (Nat.add s4 (Nat.add s3 (Nat.add s2 (Nat.add s1 s0)))))))

/-- Certified enclosure of `Real.log (X / 2^96)` for `X > 0` via `m = X / 2^e ∈ [3/4, 3/2]`
and 22-term `artanh` series on `u = (X - 2^e)/(X + 2^e) ∈ [-1/5, 1/5]`. -/
def logPtNat (X : Nat) : B :=
  bsel (Nat.beq X cS) B.zero
    (let b := bitLenNat X
     let p2b := Nat.shiftLeft 1 b
     let e := bsel (Nat.blt (Nat.mul 2 X) (Nat.mul 3 p2b)) b (Nat.add b 1)
     let p2e := Nat.shiftLeft 1 e
     let okLo := bsel (Nat.blt (Nat.mul 4 X) (Nat.mul 3 p2e)) false true
     let okHi := bsel (Nat.blt (Nat.mul 3 p2e) (Nat.mul 2 X)) false true
     let okDom := band (Nat.blt 0 X) (band okLo okHi)
     let uB := B.ofRat (Int.sub (Int.ofNat X) (Int.ofNat p2e)) (Nat.add X p2e)
     let wB := B.sq uB
     let s := oddSeriesHorner wB 22 B.zero
     let twoUS := B.scalePow2 (B.mul uB s) 1
     let logM : B := ⟨twoUS.M, Nat.add twoUS.R 1, band okDom twoUS.ok⟩
     let k : Int := Int.sub (Int.ofNat e) 96
     B.add logM (B.mul (B.ofInt k) ln2Ball))

/-- Monotone endpoint enclosure of `Real.log x` on strictly positive balls (`B.pos a = true`). -/
def log (a : B) : B :=
  let okPos := B.pos a
  let lo := B.loNat a
  let hi := B.hiNat a
  bsel okPos
    (bsel (Nat.beq lo hi)
      (logPtNat lo)
      (B.withStrict (logPtNat lo) fun lB =>
       B.withStrict (logPtNat hi) fun hB =>
       B.hull lB hB))
    ⟨0, 0, false⟩

/-! ## Trigonometric Functions `sin`, `cos`, and `cos2pi` -/

/-- Backward Horner loop for `∑_{j=0}^{k} (-w)^j / (2*j)!` starting from `acc = B.one`. -/
def cosHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul w (cosRatioB k)) acc)) fun nxt =>
      cosHorner w k nxt

/-- Backward Horner loop for `∑_{j=0}^{k} (-w)^j / (2*j + 1)!` starting from `acc = B.one`. -/
def sinHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul w (sinRatioB k)) acc)) fun nxt =>
      sinHorner w k nxt

/-- Certified `Real.cos r` for `r ∈ [-2, 2]` (`|err| ≤ 2³⁶ / 36! < 2⁻⁹⁶`), clamped to `[-1, 1]`. -/
def cosSmall (r : B) : B :=
  let okDom := band (B.le negTwo r) (B.le r B.two)
  let w := B.sq r
  let poly := cosHorner w 17 B.one
  B.inter ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩ unitSym

/-- Certified `Real.sin r` for `r ∈ [-2, 2]` (`|err| ≤ 2³⁷ / 37! < 2⁻⁹⁶`), clamped to `[-1, 1]`. -/
def sinSmall (r : B) : B :=
  let okDom := band (B.le negTwo r) (B.le r B.two)
  let w := B.sq r
  let poly := B.mul r (sinHorner w 17 B.one)
  B.inter ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩ unitSym

/-- Untrusted quadrant hint `k ≈ round(a.mid / (π / 2))` (`2³² · (2 / π) ≈ 2734260679`). -/
def quadHintK (a : B) : Int :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  let invHalfPi_32 : Nat := 2734260679
  let half64 : Nat := Nat.shiftLeft 1 63
  bsel (Nat.beq mNeg 0)
    (Int.ofNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mPos 64) invHalfPi_32) half64) 64))
    (Int.negOfNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mNeg 64) invHalfPi_32) half64) 64))

/-- Certified `Real.sin x` for all `x ∈ ℝ` via `π/2` quadrant reduction (falls back to `[-1, 1]`). -/
def sin (a : B) : B :=
  let k := quadHintK a
  let r := B.sub a (B.mul (B.ofInt k) halfPiBall)
  let okR := band (B.le negTwo r) (B.le r B.two)
  bsel okR
    (match Int.toNat (Int.emod k 4) with
     | 0 => sinSmall r
     | 1 => cosSmall r
     | 2 => B.neg (sinSmall r)
     | _ => B.neg (cosSmall r))
    ⟨cO, cS, a.ok⟩

/-- Certified `Real.cos x` for all `x ∈ ℝ` via `π/2` quadrant reduction (falls back to `[-1, 1]`). -/
def cos (a : B) : B :=
  let k := quadHintK a
  let r := B.sub a (B.mul (B.ofInt k) halfPiBall)
  let okR := band (B.le negTwo r) (B.le r B.two)
  bsel okR
    (match Int.toNat (Int.emod k 4) with
     | 0 => cosSmall r
     | 1 => B.neg (sinSmall r)
     | 2 => B.neg (cosSmall r)
     | _ => sinSmall r)
    ⟨cO, cS, a.ok⟩

/-- Untrusted integer hint `k ≈ round(4 · a.mid)` for `cos(2π a)`. -/
def quad4HintK (a : B) : Int :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  let half94 : Nat := Nat.shiftLeft 1 93
  bsel (Nat.beq mNeg 0)
    (Int.ofNat (Nat.shiftRight (Nat.add mPos half94) 94))
    (Int.negOfNat (Nat.shiftRight (Nat.add mNeg half94) 94))

/-- Certified `Real.cos (2 * Real.pi * x)` with zero `π`-cancellation on large multiples of `1/4`. -/
def cos2pi (a : B) : B :=
  let k := quad4HintK a
  let r := B.mul twoPiBall (B.sub a (B.ofRat k 4))
  let okR := band (B.le negTwo r) (B.le r B.two)
  bsel okR
    (match Int.toNat (Int.emod k 4) with
     | 0 => cosSmall r
     | 1 => B.neg (sinSmall r)
     | 2 => B.neg (cosSmall r)
     | _ => sinSmall r)
    ⟨cO, cS, a.ok⟩

/-! ## Real Power `rpow` and Binary Entropy `h2Ball` -/

/-- Certified `x ^ y = exp (y * log x)` for strictly positive `x` (`B.pos a = true`). -/
def rpow (a b : B) : B :=
  B.exp (B.mul b (B.log a))

/-- Point enclosure of binary entropy `h2 q = -(q ln q + (1 - q) ln(1 - q))` for `q ∈ [0, 1]`. -/
def h2Pt (q : B) : B :=
  bsel (bor (B.exactEq q B.zero) (B.exactEq q B.one))
    ⟨cO, 0, q.ok⟩
    (bsel (B.exactEq q B.half)
      ⟨ln2Ball.M, ln2Ball.R, q.ok⟩
      (let q1 := B.sub B.one q
       B.neg (B.add (B.mul q (B.log q)) (B.mul q1 (B.log q1)))))

/-- Unimodal enclosure of binary entropy `h2 p` on any ball `p ⊆ [0, 1]`. -/
def h2Ball (p : B) : B :=
  let okDom := band (B.nonneg p) (B.le p B.one)
  bsel okDom
    (let pLo := p.lowerBall
     let pHi := p.upperBall
     bsel (B.exactEq pLo pHi)
       (h2Pt pLo)
       (B.withStrict (h2Pt pLo) fun vLo =>
        B.withStrict (h2Pt pHi) fun vHi =>
        let lo := B.min vLo vHi
        let hi := bsel (band (B.lt pLo B.half) (B.lt B.half pHi)) ln2Ball (B.max vLo vHi)
        B.hull lo hi))
    ⟨0, 0, false⟩

/-! ## Complementary Error Function `erfc`, `erf`, and Gaussian CDF `Phi` / `PhiNeg` -/

/-- Backward Horner loop for `∑_{j=0}^{k} (-w)^j / ((2*j + 1) * j!)`. -/
def erfIntExtHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul w (erfRatioExtB k)) acc)) fun nxt =>
      erfIntExtHorner w k nxt

/-- Certified `∫₀ᵖ exp(-t²) dt` via `n + 1` Taylor terms with radius pad `pad`. -/
def erfIntSeries (p : B) (n : Nat) (pad : Nat) : B :=
  let w := B.sq p
  let q := erfIntExtHorner w n B.one
  let poly := B.mul p q
  ⟨poly.M, Nat.add poly.R pad, poly.ok⟩

/-- Backward Horner loop for asymptotic series `∑_{j=0}^{k} (-1)^j (2j - 1)!! z^j` (`z = 1/(2p²)`). -/
def erfcAsympHorner (z : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul (B.ofInt (Int.ofNat (Nat.add (Nat.mul 2 k) 1))) z) acc)) fun nxt =>
      erfcAsympHorner z k nxt

/-- Certified `erfc(p)` for nonnegative `p` (`B.nonneg p = true`):
* `p = 0`: exact `1`.
* `p ≤ 2`: 48-term Taylor (`pad = 1`, ~90-bit accuracy).
* `p ≤ 3`: 64-term Taylor (`pad = 32`, ~88-bit accuracy).
* `p ≤ 4.5`: 96-term Taylor (`pad = 2³⁴`, ~62-bit abs accuracy).
* `p ≤ 9` (with `p > 0`): alternating asymptotic bracket `[S₁₆(p), S₁₇(p)]`.
* `p ≥ 9`: `[0, 2⁻⁹⁵]`. -/
def erfcNonnegPt (p : B) : B :=
  bsel (B.nonneg p)
    (bsel (B.exactEq p B.zero)
      ⟨Nat.add cO cS, 0, p.ok⟩
      (let twoDivSqrtPi := B.scalePow2 invSqrtPiBall 1
       bsel (B.le p B.two)
         (B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeries p 47 1))) unitPos)
         (bsel (B.le p B.three)
           (B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeries p 63 32))) unitPos)
           (bsel (B.le p nineHalves)
             (B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeries p 95 (Nat.shiftLeft 1 34)))) unitPos)
             (bsel (B.le nine p)
               (B.fromNonnegBounds 0 1 p.ok)
               (bsel (B.pos p)
                 (let p2 := B.sq p
                  let z := B.inv (B.scalePow2 p2 1)
                  let aLo := erfcAsympHorner z 15 B.one
                  let aHi := erfcAsympHorner z 16 B.one
                  let pref := B.mul (B.exp (B.neg p2)) (B.div invSqrtPiBall p)
                  B.inter (B.mul pref (B.hull aLo aHi)) unitPos)
                 ⟨unitPos.M, unitPos.R, p.ok⟩))))))
    ⟨0, 0, false⟩

/-- Point/narrow-ball enclosure of `erfc(p)` for any `p : B` using `erfc(-x) = 2 - erfc(x)`. -/
def erfcPt (p : B) : B :=
  bsel (B.nonneg p)
    (erfcNonnegPt p)
    (bsel (B.nonpos p)
      (B.sub B.two (erfcNonnegPt (B.neg p)))
      (B.withStrict (erfcNonnegPt p.upperBall) fun lo =>
       B.withStrict (B.sub B.two (erfcNonnegPt (B.neg p.lowerBall))) fun hi =>
       B.hull lo hi))

/-- Antitone endpoint enclosure of `erfc(x) = (2/√π) ∫_x^∞ exp(-t²) dt` across all `ℝ`. -/
def erfc (a : B) : B :=
  bsel (Nat.beq a.R 0) (erfcPt a)
    (B.withStrict (erfcPt a.upperBall) fun lo =>
     B.withStrict (erfcPt a.lowerBall) fun hi =>
     B.hull lo hi)

/-- Certified `erf(x) = 1 - erfc(x)`. -/
def erf (a : B) : B := B.sub B.one (B.erfc a)

/-- Certified Gaussian upper tail `Φ(-x) = (1/2) erfc(x / √2)`. -/
def PhiNeg (a : B) : B := B.scalePow2 (B.erfc (B.div a sqrt2Ball)) (-1)

/-- Certified standard Gaussian CDF `Φ(x) = (1/2) erfc(-x / √2)`. -/
def Phi (a : B) : B := B.scalePow2 (B.erfc (B.div (B.neg a) sqrt2Ball)) (-1)

end B
end YuHalf.Cert


