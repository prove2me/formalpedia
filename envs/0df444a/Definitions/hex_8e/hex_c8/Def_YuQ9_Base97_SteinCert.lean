-- Prove2me | Definitions.hex_8e.hex_c8.Def_YuQ9_Base97_SteinCert
-- name    : YuQ9_Base97_SteinCert
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:11:20.455233+00:00
-- url     : https://prove2.me/theorems/8ec846a3-5a19-5c8c-b5d0-1431b7563ee3
-- title:
--   YuQ9.Base97.SteinCert: verbatim lift of upstream YuQ9/Base97/SteinCert.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Base97/SteinCert.lean (11400 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*), Mathlib module imports are kept as they are, and the body is otherwise byte-identical to upstream: 40 public constants, 0 private. Absolute-value bars were left exactly as upstream wrote them, because no module in this card's import closure defines its own abs (the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream). Verified against the 530-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_c8.hex_d0.Def_QStab_Cert_ClosureDefs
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


