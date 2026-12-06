-- Prove2me | Definitions.hex_eb.hex_52.Def_RNotes_PartI_Chapter02_Entry_2_4_4
-- name    : RNotes_PartI_Chapter02_Entry_2_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:13:53.417554+00:00
-- url     : https://prove2.me/theorems/eb52a624-49e3-5f4f-9a40-bc34dc80f740
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_4_4
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 68 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_4_4 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core
import Definitions.hex_d9.hex_6c.Def_RNotes_PartI_Chapter02_CM24Values
import Definitions.hex_14.hex_3d.Def_RNotes_PartI_Chapter02_CM24KReduction
import Definitions.hex_9c.hex_b3.Def_RNotes_PartI_Chapter02_CM24New
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.4.4

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 74
(one-based PDF page 84).
Candidate: `AB-LN-P1-C02-ENTRY-02.04.04-P01`.

Verbatim (rendered page read by eye):

    Entry 2.4.4 (p. 210). If
      A_1'^2 = (√(√65 + 7) - √(√65 - 1)) / (√(√65 + 9) - √(√65 + 7)) · √5/2
    and 2c = A_1'^6 - 11, then
      S^5(e^{-π√(13/5)}) = √(c^2 + 1) - c.

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q)^5 - RHS = 2.7e-40`.  Verdict: TRUE.

The statement asserts that the continued fraction converges and that the fifth
power of its value is the printed number; the equation for `S` follows
(`entry_2_4_4_value`).

Proof: Via the modular polynomial m13 for level 13. The K value at a = sqrt(13/5)
is A1sq^3 where A1sq is the radical expression above. This is proved by showing
both traces satisfy m13(Z) = 0 in the interval (-166, -165), and using trace
injectivity.
-/

namespace RNotes.PartI.Chapter02.Entry_2_4_4

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.CM24Core
open RNotes.PartI.Chapter02.CM24KReduction
open RNotes.PartI.Chapter02.CM24New
local notation "K" => AlgebraicReciprocity.K

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt (13 / 5))

/-- `c`, defined by `2c = A_1'^6 - 11`. -/
noncomputable def c : ℝ := (A1sq ^ 3 - 11) / 2

/-- The printed value of `S^5`. -/
noncomputable def value : ℝ :=
  Real.sqrt (c ^ 2 + 1) - c

/-- Entry 2.4.4 conditional on the K value. -/
theorem entry_2_4_4_of_K (hK : K (Real.sqrt (13/5)) = A1sq^3) :
    ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s^5=value := by
  have hp : 0 < Real.sqrt (13/5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  simpa only [AlgebraicReciprocity.q, q₀, value, c, CM24Core.radical]
    using CM24Core.entry_of_K (Real.sqrt (13/5)) (A1sq^3) hp hK


namespace Level65

open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotesQseries.PartIV.Ch19
open RNotesQseries.PartI.Ch04 (eulerPentagonalInfiniteProduct eulerPentagonalProductFactor)
open Function UpperHalfPlane
open scoped BigOperators Topology

-- Multiply the signed weight-four relation by
-- (eta(z)*eta(5z)*eta(13z)*eta(65z))^2.
-- All exponents below are natural; weight 8 and level 65.
private structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  w : ℤ

private def row : Fin 11 → Row :=
  ![⟨1,7,7,1,1⟩,
    ⟨2,2,6,6,-169⟩,
    ⟨2,4,6,4,-65⟩,
    ⟨2,6,6,2,-10⟩,
    ⟨4,2,4,6,-65⟩,
    ⟨4,4,4,4,-30⟩,
    ⟨4,6,4,2,-5⟩,
    ⟨6,2,2,6,-10⟩,
    ⟨6,4,2,4,-5⟩,
    ⟨6,6,2,2,-1⟩,
    ⟨7,1,1,7,-1⟩]

private def forward (i : Fin 11) : ℕ :=
  (row i).a + 5*(row i).b + 13*(row i).c + 65*(row i).d

private def shift (i : Fin 11) : ℕ := forward i / 24

private def exps (i : Fin 11) (d : ℕ) : ℤ :=
  if d=1 then (row i).a else if d=5 then (row i).b
  else if d=13 then (row i).c else if d=65 then (row i).d else 0

private theorem div65 : (65:ℕ).divisors = {1,5,13,65} := by
  ext d
  by_cases h : d ≤ 65
  · interval_cases d <;> norm_num [Nat.mem_divisors]
  · have hn : d ∉ (65:ℕ).divisors := fun hd => h (Nat.divisor_le hd)
    simp only [hn, Finset.mem_insert, Finset.mem_singleton, false_iff]
    omega

private theorem forward_eq (i : Fin 11) : forward i = 24*shift i := by
  fin_cases i <;> decide +kernel

private def charRoot (i : Fin 11) : ℕ :=
  5^4 * 13^(((row i).c+(row i).d)/2)

set_option maxHeartbeats 0 in
private theorem criterion (i : Fin 11) : EtaQuotientCriterion 65 (exps i) 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [etaQuotientWeight_eq_iff, div65]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div65]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div65]
    fin_cases i <;> decide +kernel
  · refine ⟨(charRoot i : ℚ), ?_⟩
    fin_cases i <;>
      norm_num [etaCharacterArgument, div65, exps, row, charRoot, Finset.prod_insert,
        zpow_natCast, zpow_ofNat] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold exps
    split_ifs <;> positivity

private theorem sturm65 : SturmBound 65 8 = 56 := by
  have hp : (65:ℕ).primeFactors = {5,13} := by
    rw [show (65:ℕ)=5*13 by decide,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 5),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)] <;> rfl
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private def bound : ℕ := 56

private noncomputable def E (R : Type*) [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    PowerSeries R := PowerSeries.expand d hd (qPochInfPS R)

private noncomputable def rowPS (R : Type*) [CommRing R] (i : Fin 11) :
    PowerSeries R :=
  PowerSeries.X^(shift i) *
    E R 1 (by decide) ^ (row i).a *
    E R 5 (by decide) ^ (row i).b *
    E R 13 (by decide) ^ (row i).c *
    E R 65 (by decide) ^ (row i).d

private theorem cast_rowPS (i : Fin 11) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i) = rowPS ℂ i := by
  simp only [rowPS,E,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_expand,
    map_qPochInfPS]

-- The finite products are represented by actual formal power series.

private noncomputable def finiteE (d : ℕ) : ℕ → PowerSeries ℤ
  | 0 => 1
  | n+1 => finiteE d n * (1-(PowerSeries.X : PowerSeries ℤ)^(d*(n+1)))

private theorem finiteE_expand (d N : ℕ) (hd : d ≠ 0) :
    finiteE d N = PowerSeries.expand d hd
      (∏ k ∈ Finset.range N, (1-(PowerSeries.X : PowerSeries ℤ)^(k+1))) := by
  induction N with
  | zero => simp [finiteE]
  | succ n ih =>
      rw [finiteE,Finset.prod_range_succ,map_mul,← ih,map_sub,map_one,map_pow,
        PowerSeries.expand_X,← pow_mul]

private def Agree (p q : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n ≤ bound → p.coeff n = q.coeff n

private theorem agree_mul {p p' q q' : PowerSeries ℤ}
    (hp : Agree p p') (hq : Agree q q') :
    Agree (p*q) (p'*q') := by
  intro n hn
  simp only [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [hp k (hk'.trans hn),hq (n-k) ((Nat.sub_le _ _).trans hn)]

private theorem agree_pow {p q : PowerSeries ℤ} (h : Agree p q) (e : ℕ) :
    Agree (p^e) (q^e) := by
  induction e with
  | zero => intro n hn; simp
  | succ e ih => simpa only [pow_succ] using agree_mul ih h

private theorem agree_E (d : ℕ) (hd : d ≠ 0) :
    Agree (E ℤ d hd) (finiteE d (bound/d+1)) := by
  intro n hn
  rw [E,finiteE_expand d _ hd,PowerSeries.coeff_expand,PowerSeries.coeff_expand]
  split_ifs
  · exact coeff_qPochInfPS_eq_coeff_finite_product_of_lt ℤ (n/d) (bound/d+1)
      (Nat.lt_succ_of_le (Nat.div_le_div_right hn))
  · rfl

private noncomputable def finiteRowPS (i : Fin 11) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ)^(shift i) * finiteE 1 (bound/1+1)^(row i).a *
    finiteE 5 (bound/5+1)^(row i).b *
    finiteE 13 (bound/13+1)^(row i).c *
    finiteE 65 (bound/65+1)^(row i).d

private theorem row_agree (i : Fin 11) : Agree (rowPS ℤ i) (finiteRowPS i) := by
  unfold rowPS finiteRowPS
  exact agree_mul (agree_mul (agree_mul (agree_mul
    (fun _ _ => rfl) (agree_pow (agree_E 1 (by decide)) _))
    (agree_pow (agree_E 5 (by decide)) _))
    (agree_pow (agree_E 13 (by decide)) _))
    (agree_pow (agree_E 65 (by decide)) _)

private def seed (m : ℕ) : List ℤ :=
  (List.range (bound+1)).map fun n => if n=m then 1 else 0

private def step (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

private def factorVec (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0, a => a
  | n+1, a => step (factorVec d n a) (d*(n+1))

private def lane (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0, a => a
  | e+1, a => factorVec d (bound/d+1) (lane d e a)

private def rowVec (i : Fin 11) : List ℤ :=
  lane 65 (row i).d (lane 13 (row i).c (lane 5 (row i).b
    (lane 1 (row i).a (seed (shift i)))))

private def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, n ≤ bound → a[n]? = some (p.coeff n)

private lemma seed_rep (m : ℕ) : Rep (seed m) ((PowerSeries.X : PowerSeries ℤ)^m) := by
  intro n hn
  simp only [seed,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

private lemma step_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step a d) (p*(1-(PowerSeries.X : PowerSeries ℤ)^d)) := by
  intro n hn
  rw [step,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs : (List.replicate d (0:ℤ) ++ a)[n]? = some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by simpa only [List.length_replicate] using hd),
        List.length_replicate]
      exact ha _ ((Nat.sub_le _ _).trans hn)
    rw [hs]
    simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_pos hd]
  · have hlt : n < d := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0:ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_neg hd]

private lemma factorVec_rep (d N : ℕ) (a : List ℤ) (p : PowerSeries ℤ)
    (ha : Rep a p) : Rep (factorVec d N a) (p*finiteE d N) := by
  induction N with
  | zero => simpa only [factorVec,finiteE,mul_one] using ha
  | succ n ih =>
      simpa only [factorVec,finiteE,mul_assoc] using
        step_rep _ _ (d*(n+1)) ih

private lemma lane_rep (d e : ℕ) (a : List ℤ) (p : PowerSeries ℤ)
    (ha : Rep a p) : Rep (lane d e a) (p*finiteE d (bound/d+1)^e) := by
  induction e with
  | zero => simpa only [lane,pow_zero,mul_one] using ha
  | succ e ih =>
      simpa only [lane,pow_succ,mul_assoc] using factorVec_rep d (bound/d+1) _ _ ih

private lemma row_rep (i : Fin 11) : Rep (rowVec i) (finiteRowPS i) := by
  unfold rowVec finiteRowPS
  exact lane_rep _ _ _ _ (lane_rep _ _ _ _ (lane_rep _ _ _ _
    (lane_rep _ _ _ _ (seed_rep _))))

private def expected : Fin 11 → List ℤ :=
  ![[0,0,0,0,0,0,0,0,1,-1,-1,0,0,-6,7,8,0,0,7,-14,-22,-7,7,27,-7,14,42,-49,-91,49,43,-49,98,112,-6,-98,-154,49,-49,-126,147,357,-343,-177,71,-216,-14,147,558,329,-92,-147,252,-518,-350,750,-266],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-1,2,1,0,2,2,-6,-4,-4,6,1,-2,18,2,-12,-8,2,-16,-6,26,23,18,-39,6,-21,-54,23,30,23,-10,40,-16,-6,-42,2],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-1,2,1,-2,6,4,-10,-6,-5,4,-2,8,25,12,-30,-14,16,-46,-5,46,41,6,-32,10,-51,-90,-21,158,15,-4,116,-94,-51,-112,91,80,-8,22,100,-130],
    [0,0,0,0,0,0,0,0,0,0,1,-2,-1,2,1,-4,10,6,-14,-8,-2,-6,-9,26,36,26,-48,-16,14,-88,-27,112,78,-52,24,-2,-103,-160,-39,314,13,12,235,-42,-416,-156,208,-6,265,-82,356,-428,-764,264,-76,-50,533],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-4,2,8,-5,-6,-2,4,-7,10,21,8,-28,-34,21,-38,16,56,41,-2,-32,12,-84,-74,-37,164,32,16,162,-166,-121,-128,96,80,20,138,46,-84],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-4,2,8,-5,-8,6,0,-23,20,32,16,-38,-28,6,-72,-6,112,132,-64,12,-36,-158,-128,-39,304,-2,80,210,-48,-486,-160,236,-152,436,168,330,-468,-760,360,-222,40,398],
    [0,0,0,0,0,0,0,0,0,1,-4,2,8,-5,-10,14,-4,-39,30,47,8,-40,10,-29,-126,-52,192,227,-106,109,-32,-342,-402,118,410,106,212,271,116,-1236,-96,416,-270,499,868,594,-1300,-800,-634,338,-536,1396,3100,-2194,-186,-870,-768],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-6,9,10,-30,-2,23,24,-20,-10,17,-70,-44,78,182,-74,5,-62,-266,-36,60,410,-14,106,100,-212,-570,-202,383,-360,682,306,514,-330,-900,210,-547,88,474],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,-6,9,10,-30,-4,35,6,-40,50,20,-110,-101,108,232,-104,110,20,-382,-450,188,510,211,530,-60,-224,-1524,-158,593,-230,909,1034,794,-1716,-130,-858,50,-964,893,3508,-2614,334,-990,-818],
    [0,0,0,0,0,0,0,0,1,-6,9,10,-30,-6,47,-12,-60,110,27,-174,-122,178,162,-138,283,234,-538,-1024,369,464,293,1116,678,-458,-2851,-778,111,794,971,3764,832,-4188,-118,-2132,346,-2166,4706,3792,-2317,-2886,263,-172,-9848,10542,3135,4900,-131],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-7,14,7,-49,20,42,27,-56,-84,76,-49,71,153,13,-238,-147,22,-118,414,239,301,-602,-377,316,-679,139,281,798,105,258,-265,-660,-636,-721,1178,-643]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowVec_eq (i : Fin 11) : rowVec i = expected i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_zero (n : Fin 57) :
    (∑ i : Fin 11, (row i).w * ((expected i)[n.val]?).getD 0) = 0 := by
  fin_cases n <;> decide +kernel

private theorem coeff_row (i : Fin 11) (n : ℕ) (hn : n ≤ bound) :
    (rowPS ℤ i).coeff n = ((expected i)[n]?).getD 0 := by
  have h := row_rep i n hn
  rw [rowVec_eq] at h
  rw [row_agree i n hn,h] <;> rfl

-- Analytic realization, including absolute convergence of every series.
private def Realizes (P : PowerSeries ℂ) (z v : ℂ) : Prop :=
  HasSum (fun n : ℕ => P.coeff n * z^n) v ∧
    Summable (fun n : ℕ => ‖P.coeff n * z^n‖)

private lemma realizes_X (s : ℕ) (z : ℂ) :
    Realizes ((PowerSeries.X : PowerSeries ℂ)^s) z (z^s) := by
  have h : HasSum
      (fun n : ℕ => ((PowerSeries.X : PowerSeries ℂ)^s).coeff n*z^n)
      (((PowerSeries.X : PowerSeries ℂ)^s).coeff s*z^s) :=
    hasSum_single s (by intro n hn; simp [PowerSeries.coeff_X_pow,hn])
  have hn : HasSum
      (fun n : ℕ => ‖((PowerSeries.X : PowerSeries ℂ)^s).coeff n*z^n‖)
      ‖((PowerSeries.X : PowerSeries ℂ)^s).coeff s*z^s‖ :=
    hasSum_single s (by intro n hn; simp [PowerSeries.coeff_X_pow,hn])
  exact ⟨by simpa [PowerSeries.coeff_X_pow] using h, hn.summable⟩

private lemma realizes_mul {P Q : PowerSeries ℂ} {z p q : ℂ}
    (hP : Realizes P z p) (hQ : Realizes Q z q) :
    Realizes (P*Q) z (p*q) := by
  let f : ℕ → ℂ := fun n => P.coeff n * z^n
  let g : ℕ → ℂ := fun n => Q.coeff n * z^n
  have he (n : ℕ) :
      (∑ k ∈ Finset.range (n+1), f k*g (n-k)) = (P*Q).coeff n*z^n := by
    simp only [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    dsimp [f,g]
    rw [show z^n=z^k*z^(n-k) by rw [← pow_add,Nat.add_sub_of_le hkn]]
    ring
  have hs := hasSum_sum_range_mul_of_summable_norm hP.2 hQ.2
  change HasSum (fun n => ∑ k ∈ Finset.range (n+1), f k*g (n-k))
    ((∑' n, f n)*(∑' n, g n)) at hs
  rw [show (∑' n, f n)=p from hP.1.tsum_eq,
    show (∑' n, g n)=q from hQ.1.tsum_eq] at hs
  exact ⟨hs.congr_fun (fun n => (he n).symm),
    (summable_norm_sum_mul_range_of_summable_norm hP.2 hQ.2).congr
      (fun n => congrArg norm (he n))⟩

private lemma realizes_pow {P : PowerSeries ℂ} {z p : ℂ}
    (hP : Realizes P z p) (e : ℕ) : Realizes (P^e) z (p^e) := by
  induction e with
  | zero => simpa only [pow_zero] using realizes_X 0 z
  | succ e ih => simpa only [pow_succ] using realizes_mul ih hP

private noncomputable def multiples (d : ℕ) (hd : 0 < d) :
    ℕ ≃ {k : ℕ // d ∣ k} where
  toFun m := ⟨d*m,⟨m,rfl⟩⟩
  invFun k := k.1/d
  left_inv m := by simp [Nat.mul_div_right m hd]
  right_inv k := by
    rcases k with ⟨k,hk⟩
    apply Subtype.ext
    dsimp
    rw [← Nat.mul_comm,Nat.div_mul_cancel hk]

private lemma realizes_E (d : ℕ) (hd : d ≠ 0) (z : ℂ) (hz : ‖z‖ < 1) :
    Realizes (E ℂ d hd) z (eulerPentagonalInfiniteProduct (z^d)) := by
  have hz' : ‖z^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hd
  have hbase : HasSum (fun n : ℕ => (qPochInfPS ℂ).coeff n * (z^d)^n)
      (eulerPentagonalInfiniteProduct (z^d)) := by
    rw [eulerPentagonalInfiniteProduct_eq_tsum_qPochInfPS_coeff _ hz']
    apply Summable.hasSum
    simpa only [coeff_qPochInfPS_eq_pentagonalSign] using
      summable_pentagonalSign_mul_pow (z^d) hz'
  let f : ℕ → ℂ := fun k => (E ℂ d hd).coeff k * z^k
  have hsupport : Function.support f ⊆ {k : ℕ | d ∣ k} := by
    intro k hk
    by_contra h
    have hdv : ¬ d ∣ k := h
    exact hk (by
      dsimp [f,E]
      rw [PowerSeries.coeff_expand,if_neg hdv,zero_mul])
  have hsub : HasSum (f ∘ (fun k : {k : ℕ // d ∣ k} => k.1))
      (eulerPentagonalInfiniteProduct (z^d)) := by
    rw [← (multiples d (Nat.pos_of_ne_zero hd)).hasSum_iff]
    convert hbase using 1
    ext m
    dsimp [f,E,multiples]
    rw [PowerSeries.coeff_expand]
    have hm : d ∣ d*m := dvd_mul_right d m
    simp [hm,Nat.mul_div_right m (Nat.pos_of_ne_zero hd),pow_mul]
  refine ⟨(hasSum_subtype_iff_of_support_subset hsupport).mp hsub, ?_⟩
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro n
  rw [E,PowerSeries.coeff_expand]
  split_ifs with h
  · rw [coeff_qPochInfPS_eq_pentagonalSign,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n)
      (norm_pentagonalSign_cast_le (n/d))
  · simp [pow_nonneg (norm_nonneg z)]

private lemma qParam_scale (h : ℝ) (d : ℕ) (z : ℂ) :
    Periodic.qParam h ((d:ℂ)*z) = (Periodic.qParam h z)^d := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase24 (z : ℂ) :
    (Periodic.qParam 24 z)^24 = Periodic.qParam 1 z := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  norm_num <;> ring

private lemma eta_factor (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z) = (Periodic.qParam 24 z)^d *
      eulerPentagonalInfiniteProduct ((Periodic.qParam 1 z)^d) := by
  unfold ModularForm.eta eulerPentagonalInfiniteProduct
  rw [qParam_scale 24 d z]
  congr 1
  apply tprod_congr
  intro n
  change 1-(Periodic.qParam 1 ((d:ℂ)*z))^(n+1) =
    eulerPentagonalProductFactor ((Periodic.qParam 1 z)^d) n
  rw [qParam_scale 1 d z,eulerPentagonalProductFactor]

private lemma rowEta (i : Fin 11) (z : ℂ) :
    etaQuotient 65 (exps i) z =
      ModularForm.eta z^(row i).a * ModularForm.eta (5*z)^(row i).b *
      ModularForm.eta (13*z)^(row i).c * ModularForm.eta (65*z)^(row i).d := by
  rw [etaQuotient,div65]
  simp [exps,Finset.prod_insert,zpow_natCast]
  <;> ring

private lemma rowValue (i : Fin 11) (z : ℍ) :
    Realizes (rowPS ℂ i) (Periodic.qParam 1 (z:ℂ))
      (etaQuotient 65 (exps i) (z:ℂ)) := by
  let q := Periodic.qParam 1 (z:ℂ)
  let p := Periodic.qParam 24 (z:ℂ)
  let e := eulerPentagonalInfiniteProduct
  have hq : ‖q‖ < 1 := by
    change ‖Periodic.qParam (1 : ℝ) (z : ℂ)‖ < 1
    exact Periodic.norm_qParam_lt_one (h := (1 : ℝ)) (by norm_num) z.im_pos
  have h := realizes_mul (realizes_mul (realizes_mul (realizes_mul
    (realizes_X (shift i) q)
    (realizes_pow (realizes_E 1 (by decide) q hq) (row i).a))
    (realizes_pow (realizes_E 5 (by decide) q hq) (row i).b))
    (realizes_pow (realizes_E 13 (by decide) q hq) (row i).c))
    (realizes_pow (realizes_E 65 (by decide) q hq) (row i).d)
  have heq : etaQuotient 65 (exps i) (z:ℂ) =
      q^(shift i)*e (q^1)^(row i).a*e (q^5)^(row i).b*
        e (q^13)^(row i).c*e (q^65)^(row i).d := by
    have h1 : ModularForm.eta (z:ℂ) = p^1 * e (q^1) := by
      simpa only [p,q,e,Nat.cast_one,one_mul] using eta_factor 1 (z:ℂ)
    have h5 : ModularForm.eta (5*(z:ℂ)) = p^5 * e (q^5) := by
      simpa only [p,q,e,Nat.cast_ofNat] using eta_factor 5 (z:ℂ)
    have h13 : ModularForm.eta (13*(z:ℂ)) = p^13 * e (q^13) := by
      simpa only [p,q,e,Nat.cast_ofNat] using eta_factor 13 (z:ℂ)
    have h65 : ModularForm.eta (65*(z:ℂ)) = p^65 * e (q^65) := by
      simpa only [p,q,e,Nat.cast_ofNat] using eta_factor 65 (z:ℂ)
    rw [rowEta,h1,h5,h13,h65]
    change (p^1*e (q^1))^(row i).a * (p^5*e (q^5))^(row i).b *
      (p^13*e (q^13))^(row i).c * (p^65*e (q^65))^(row i).d = _
    have hp : p^(forward i)=q^(shift i) := by
      rw [forward_eq,pow_mul]
      exact congrArg (fun x : ℂ => x^(shift i)) (phase24 (z:ℂ))
    rw [← hp]
    unfold forward
    simp only [mul_pow,← pow_mul,pow_add,one_mul,pow_one] <;> ring
  rw [heq]
  exact h

set_option maxHeartbeats 0 in
private theorem eta_identity (z : ℍ) :
    (∑ i : Fin 11, ((row i).w:ℂ)*etaQuotient 65 (exps i) (z:ℂ)) = 0 := by
  classical
  let F : Fin 11 → ModularForm (Gamma0Real 65) 8 := fun i =>
    Classical.choose (etaQuotientModularCriterion 65 (exps i) 8 (criterion i))
  have hF (i : Fin 11) (w : ℍ) : F i w = etaQuotient 65 (exps i) (w:ℂ) :=
    Classical.choose_spec (etaQuotientModularCriterion 65 (exps i) 8 (criterion i)) w
  have hper := gamma0_one_mem_strictPeriods 65
  have hpos : (0:ℝ) < 1 := by norm_num
  have hc (i : Fin 11) (n : ℕ) :
      (gamma0QExpansion (F i)).coeff n = (rowPS ℂ i).coeff n := by
    symm
    change (rowPS ℂ i).coeff n = (UpperHalfPlane.qExpansion 1 (F i)).coeff n
    refine ModularFormClass.qExpansion_coeff_unique
      (c := fun m => (rowPS ℂ i).coeff m) hpos hper ?_ n
    intro w
    rw [hF]
    simpa only [smul_eq_mul] using (rowValue i w).1
  let G : ModularForm (Gamma0Real 65) 8 :=
    ∑ i : Fin 11, ((row i).w:ℂ) • F i
  have hGcoeff (n : ℕ) : (gamma0QExpansion G).coeff n =
      ∑ i : Fin 11, ((row i).w:ℂ)*(rowPS ℂ i).coeff n := by
    let Q : ModularForm (Gamma0Real 65) 8 →+ PowerSeries ℂ :=
      ModularForm.qExpansionAddHom (h := (1 : ℝ)) hpos hper 8
    change (PowerSeries.coeff n) (Q (∑ i : Fin 11, ((row i).w:ℂ) • F i)) = _
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (UpperHalfPlane.qExpansion 1 (((row i).w:ℂ) • F i)).coeff n = _
    rw [ModularFormClass.qExpansion_smul hpos hper,
      PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul]
    change ((row i).w:ℂ)*(gamma0QExpansion (F i)).coeff n = _
    rw [hc]
  have hG : G=0 := by
    apply sturm_theorem 65 8 (by decide) G
    intro n hn
    rw [sturm65] at hn
    have hn' : n ≤ bound := hn
    rw [hGcoeff]
    have he (i : Fin 11) :
        (rowPS ℂ i).coeff n = (((expected i)[n]?).getD 0 : ℤ) := by
      rw [← cast_rowPS,PowerSeries.coeff_map,coeff_row i n hn'] <;> rfl
    simp_rw [he]
    exact_mod_cast finite_zero ⟨n,Nat.lt_succ_of_le hn⟩
  let ev : ModularForm (Gamma0Real 65) 8 →+ ℂ :=
    { toFun := fun g => g z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hv := congrArg ev hG
  change ev (∑ i : Fin 11, ((row i).w:ℂ) • F i) = 0 at hv
  rw [map_sum] at hv
  have he (i : Fin 11) : ev (((row i).w:ℂ) • F i) =
      ((row i).w:ℂ)*etaQuotient 65 (exps i) (z:ℂ) := by
    change ((row i).w:ℂ)*F i z = _
    rw [hF]
  simpa only [he] using hv

-- The phases on the line Re tau = 1/2 are kept explicitly.

private noncomputable def phase : ℂ :=
  Complex.exp ((Real.pi:ℂ)*Complex.I/24)

private lemma phase_pow : phase^24 = (-1:ℂ) := by
  rw [phase,← Complex.exp_nat_mul]
  rw [show ((24:ℕ):ℂ)*((Real.pi:ℂ)*Complex.I/24) =
    (Real.pi:ℂ)*Complex.I by norm_num <;> ring,Complex.exp_pi_mul_I]

private lemma eta_halfline (a : ℝ) (ha : 0 < a) (d : ℕ) (hd : 0 < d)
    (hodd : (-1:ℂ)^d = -1) :
    ModularForm.eta ((d:ℂ)*AlgebraicReciprocity.tau a) = phase^d*(AlgebraicReciprocity.F ((d:ℝ)*a):ℂ) := by
  let b : ℝ := (d:ℝ)*a
  have hb : 0 < b := mul_pos (by exact_mod_cast hd) ha
  have harg : 2*(Real.pi:ℂ)*Complex.I*((d:ℂ)*AlgebraicReciprocity.tau a) =
      (d:ℂ)*((Real.pi:ℂ)*Complex.I)+((-Real.pi*b:ℝ):ℂ) := by
    calc
      _ = (d:ℂ)*((Real.pi:ℂ)*Complex.I) +
        (Real.pi:ℂ)*(d:ℂ)*(a:ℂ)*(Complex.I*Complex.I) := by
          unfold AlgebraicReciprocity.tau
          ring
      _ = _ := by rw [Complex.I_mul_I]; dsimp [b]; push_cast; ring
  have hq : Periodic.qParam 1 ((d:ℂ)*AlgebraicReciprocity.tau a) = ((-AlgebraicReciprocity.q b:ℝ):ℂ) := by
    unfold Periodic.qParam AlgebraicReciprocity.q
    simp only [Complex.ofReal_one,div_one]
    rw [harg,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,hodd,
      ← Complex.ofReal_exp] <;> push_cast <;> ring
  have he : Periodic.qParam 24 ((d:ℂ)*AlgebraicReciprocity.tau a) =
      phase^d * (Real.exp (-Real.pi*b/24):ℂ) := by
    unfold Periodic.qParam phase
    rw [show (2*(Real.pi:ℂ)*Complex.I*((d:ℂ)*AlgebraicReciprocity.tau a)/((24:ℝ):ℂ)) =
      (d:ℂ)*((Real.pi:ℂ)*Complex.I/24)+((-Real.pi*b/24:ℝ):ℂ) by
        rw [harg]
        push_cast
        ring,Complex.exp_add,Complex.exp_nat_mul,← Complex.ofReal_exp]
  have hprod : (∏' n : ℕ, (1-(((-AlgebraicReciprocity.q b:ℝ):ℂ))^(n+1))) =
      (RNotes.PartI.Chapter02.f (AlgebraicReciprocity.q b):ℂ) := by
    unfold RNotes.PartI.Chapter02.f
    rw [RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast _ _
      (by rw [abs_neg,abs_of_pos (nome_pos b)]; exact nome_lt_one b hb)]
    change (∏' n : ℕ, (1-(((-AlgebraicReciprocity.q b:ℝ):ℂ))^(n+1))) =
      RNotes.qPochhammerInfinity ((-AlgebraicReciprocity.q b:ℝ):ℂ)
        ((-AlgebraicReciprocity.q b:ℝ):ℂ)
    unfold RNotes.qPochhammerInfinity
    apply tprod_congr
    intro n
    simp [RNotes.qPochhammerFactor,pow_succ,mul_comm]
  unfold ModularForm.eta
  rw [he]
  simp only [ModularForm.eta_q,hq,hprod]
  change phase^d*(Real.exp (-Real.pi*b/24):ℂ)*(f (AlgebraicReciprocity.q b):ℂ) = _
  unfold AlgebraicReciprocity.F
  dsimp only [b]
  push_cast <;> ring

private noncomputable def half (a : ℝ) (ha : 0 < a) : ℍ :=
  ⟨AlgebraicReciprocity.tau a, by
    unfold AlgebraicReciprocity.tau
    rw [show (1+(a:ℂ)*Complex.I)/2 =
      (1/2:ℂ)+((a/2:ℝ):ℂ)*Complex.I by push_cast; ring]
    have h : ((1/2:ℂ)+((a/2:ℝ):ℂ)*Complex.I).im = a/2 := by
      norm_num [Complex.add_im,Complex.mul_im,Complex.div_im,Complex.normSq]
    rw [h]
    exact div_pos ha (by norm_num)⟩

private noncomputable def rowR (i : Fin 11) (a b c d : ℝ) : ℝ :=
  (-1:ℝ)^(shift i)*a^(row i).a*b^(row i).b*c^(row i).c*d^(row i).d

private lemma row_half (a : ℝ) (ha : 0 < a) (i : Fin 11) :
    etaQuotient 65 (exps i) (half a ha : ℂ) =
      (rowR i (AlgebraicReciprocity.F a) (AlgebraicReciprocity.F (5*a)) (AlgebraicReciprocity.F (13*a)) (AlgebraicReciprocity.F (65*a)):ℂ) := by
  rw [rowEta]
  change ModularForm.eta (AlgebraicReciprocity.tau a)^(row i).a * ModularForm.eta (5*AlgebraicReciprocity.tau a)^(row i).b *
    ModularForm.eta (13*AlgebraicReciprocity.tau a)^(row i).c * ModularForm.eta (65*AlgebraicReciprocity.tau a)^(row i).d = _
  have h1 : ModularForm.eta (AlgebraicReciprocity.tau a) = phase*(AlgebraicReciprocity.F a:ℂ) := by
    simpa using eta_halfline a ha 1 (by decide) (by norm_num)
  have h5 : ModularForm.eta (5*AlgebraicReciprocity.tau a) = phase^5*(AlgebraicReciprocity.F (5*a):ℂ) := by
    simpa using eta_halfline a ha 5 (by decide) (by norm_num)
  have h13 : ModularForm.eta (13*AlgebraicReciprocity.tau a) = phase^13*(AlgebraicReciprocity.F (13*a):ℂ) := by
    simpa using eta_halfline a ha 13 (by decide) (by norm_num)
  have h65 : ModularForm.eta (65*AlgebraicReciprocity.tau a) = phase^65*(AlgebraicReciprocity.F (65*a):ℂ) := by
    simpa using eta_halfline a ha 65 (by decide) (by norm_num)
  rw [h1,h5,h13,h65]
  unfold rowR
  push_cast
  have hp : phase^(forward i) = (-1:ℂ)^(shift i) := by
    rw [forward_eq,pow_mul,phase_pow]
  rw [← hp]
  unfold forward
  simp only [mul_pow,← pow_mul,pow_add,one_mul,pow_one] <;> ring

private lemma real_identity (a : ℝ) (ha : 0 < a) :
    (∑ i : Fin 11, ((row i).w:ℝ) *
      rowR i (AlgebraicReciprocity.F a) (AlgebraicReciprocity.F (5*a)) (AlgebraicReciprocity.F (13*a)) (AlgebraicReciprocity.F (65*a))) = 0 := by
  have h := eta_identity (half a ha)
  simp_rw [row_half a ha] at h
  exact_mod_cast h

private lemma ratio_poly (A B C D : ℝ) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : (∑ i : Fin 11, ((row i).w:ℝ)*rowR i A B C D)=0) :
    let P := A/C
    let Q := B/D
    P*Q^7-P^7*Q-169*P^2*Q^2+65*P^2*Q^4-10*P^2*Q^6+
      65*P^4*Q^2-30*P^4*Q^4+5*P^4*Q^6-10*P^6*Q^2+
      5*P^6*Q^4-P^6*Q^6=0 := by
  dsimp only
  calc
    _ = (∑ i : Fin 11, ((row i).w:ℝ)*rowR i A B C D)/(C^8*D^8) := by
      norm_num [Fin.sum_univ_succ,rowR,shift,forward,row] <;>
        field_simp [hC,hD] <;> ring
    _ = 0 := by rw [h,zero_div]

-- Entirely algebraic specialization at PQ = sqrt(13).
private lemma normalized (P Q : ℝ) (hP : 0<P) (hQ : 0<Q)
    (hpq : P*Q=Real.sqrt 13)
    (h : P*Q^7-P^7*Q-169*P^2*Q^2+65*P^2*Q^4-10*P^2*Q^6+
      65*P^4*Q^2-30*P^4*Q^4+5*P^4*Q^6-10*P^6*Q^2+
      5*P^6*Q^4-P^6*Q^6=0) :
    let y := Q/P
    let v := P/Q
    y^3-v^3-10*(y^2+v^2)+10*Real.sqrt 13*(y+v)-56=0 := by
  let y := Q/P
  let v := P/Q
  change y^3-v^3-10*(y^2+v^2)+10*Real.sqrt 13*(y+v)-56=0
  have hs : Real.sqrt (13:ℝ)^2=13 := Real.sq_sqrt (by norm_num)
  have hPQ2 : P^2*Q^2=13 := by rw [← mul_pow,hpq,hs]
  have hPQ4 : (P*Q)^4=169 := by
    rw [hpq,show (4:ℕ)=2*2 by decide,pow_mul,hs] <;> norm_num
  have h1 : P*Q^7=169*y^3 := by
    rw [← hPQ4]
    dsimp [y]
    field_simp [hP.ne'] <;> ring
  have h2 : P^7*Q=169*v^3 := by
    rw [← hPQ4]
    dsimp [v]
    field_simp [hQ.ne'] <;> ring
  have hP2 : P^2=Real.sqrt 13*v := by
    rw [← hpq]
    dsimp [v]
    field_simp [hQ.ne'] <;> ring
  have hQ2 : Q^2=Real.sqrt 13*y := by
    rw [← hpq]
    dsimp [y]
    field_simp [hP.ne'] <;> ring
  have hP4 : P^4=13*v^2 := by
    rw [show P^4=(P^2)^2 by ring,hP2,mul_pow,hs]
  have hQ4 : Q^4=13*y^2 := by
    rw [show Q^4=(Q^2)^2 by ring,hQ2,mul_pow,hs]
  have hreg : P*Q^7-P^7*Q-169*(P^2*Q^2)-
      10*(P^2*Q^2)*(P^4+Q^4)+65*(P^2*Q^2)*(P^2+Q^2)-
      30*(P^2*Q^2)^2+5*(P^2*Q^2)^2*(P^2+Q^2)-(P^2*Q^2)^3=0 := by
    linear_combination h
  rw [h1,h2,hPQ2,hP4,hQ4,hP2,hQ2] at hreg
  linear_combination (1/169:ℝ)*hreg

private lemma quartic (y v : ℝ) (hy : 0<y) (hv : 0<v) (hyv : y*v=1)
    (hn : y^3-v^3-10*(y^2+v^2)+10*Real.sqrt 13*(y+v)-56=0)
    (hky : k13=5*Real.sqrt 5*y^3) :
    let t := y-v
    t^4-14*t^3+13*t^2-8*t+64=0 := by
  let t := y-v
  let s := y+v
  change t^4-14*t^3+13*t^2-8*t+64=0
  have hdiff : y^3-v^3=t^3+3*t := by
    dsimp [t]
    linear_combination 3*(y-v)*hyv
  have hsum : y^2+v^2=t^2+2 := by
    dsimp [t]
    linear_combination 2*hyv
  have hst : s^2=t^2+4 := by
    dsimp [s,t]
    linear_combination 4*hyv
  rw [hdiff,hsum] at hn
  have he : t^3-10*t^2+3*t-76= -(10*Real.sqrt 13*s) := by
    dsimp [s]
    linarith only [hn]
  have hs : Real.sqrt (13:ℝ)^2=13 := Real.sq_sqrt (by norm_num)
  have hsq : (t^3-10*t^2+3*t-76)^2=1300*(t^2+4) := by
    rw [he,neg_sq,mul_pow,mul_pow,hs,hst] <;> ring
  have hf : (t-3)^2*(t^4-14*t^3+13*t^2-8*t+64)=0 := by
    linear_combination hsq
  have ht3 : t≠3 := by
    intro ht
    have hy3 : 3<y := by dsimp [t] at ht; linarith
    have hp : (3:ℝ)^3<y^3 := by gcongr
    have hs5 : 2<Real.sqrt (5:ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
    have hk : 270<k13 := by
      rw [hky]
      calc
        (270:ℝ) = 10*3^3 := by norm_num
        _ < 10*y^3 := mul_lt_mul_of_pos_left hp (by norm_num)
        _ < 5*Real.sqrt 5*y^3 :=
          mul_lt_mul_of_pos_right
            (by linarith only [hs5] : (10:ℝ)<5*Real.sqrt 5) (pow_pos hy 3)
    linarith [k13_box.2]
  exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr ht3))

set_option maxHeartbeats 0 in
private lemma root_of_quartic (y v : ℝ) (hy : 0<y) (hv : 0<v)
    (hyv : y*v=1) (hky : k13=5*Real.sqrt 5*y^3)
    (hH : (y-v)^4-14*(y-v)^3+13*(y-v)^2-8*(y-v)+64=0) :
    m13 (trace k13)=0 := by
  let t := y-v
  let s := y+v
  let Z := trace k13
  let U := 125*(t^2+4)*(t^2+1)^2
  let A := U^2-5310000*U-4281250000
  let B := 24900*U+218750000
  change t^4-14*t^3+13*t^2-8*t+64=0 at hH
  have hs5 : Real.sqrt (5:ℝ)^2=5 := Real.sq_sqrt (by norm_num)
  have hs5p : 0<Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hyv3 : y^3*v^3=1 := by rw [← mul_pow,hyv,one_pow]
  have hC : (5*Real.sqrt (5:ℝ))^2=125 := by rw [mul_pow,hs5]; norm_num
  have hi : 125/k13=5*Real.sqrt 5*v^3 := by
    rw [hky]
    apply (div_eq_iff (mul_ne_zero (by positivity : 5*Real.sqrt (5:ℝ) ≠ 0)
      (pow_ne_zero 3 hy.ne'))).2
    calc
      _ = (5*Real.sqrt 5)^2*(y^3*v^3) := by rw [hC,hyv3,mul_one]
      _ = _ := by ring
  have hsum : y^3+v^3=s*(t^2+1) := by
    dsimp [s,t]
    linear_combination (y+v)*hyv
  have hst : s^2=t^2+4 := by dsimp [s,t]; linear_combination 4*hyv
  have hZ : Z= -(5*Real.sqrt 5)*(s*(t^2+1)) := by
    dsimp [Z,trace]
    rw [hi,hky,← hsum]
    ring
  have hU : Z^2=U := by
    rw [hZ,mul_pow,neg_sq,hC,mul_pow,hst]
    dsimp only [U]
    ring
  have hcert : A^2-U*B^2=0 := by
    dsimp only [A,B,U]
    linear_combination (334084000000000000 +
      41760500000000000*t +
      191119312500000000*t^2 +
      88488187500000000*t^3 +
      468613335937500000*t^4 +
      81757345703125000*t^5 +
      376615587158203125*t^6 +
      131596526855468750*t^7 +
      137975660888671875*t^8 +
      71623614257812500*t^9 +
      28339942626953125*t^10 +
      17119926269531250*t^11 +
      3494057373046875*t^12 +
      2039515625000000*t^13 +
      249325927734375*t^14 +
      113715332031250*t^15 +
      8726806640625*t^16 +
      665039062500*t^17 +
      50537109375*t^18 +
      3417968750*t^19 +
      244140625*t^20)*hH
  have hZL : -166<Z := k13_actual_interval.1
  have hZU : Z< -165 := k13_actual_interval.2
  have hU0 : 0≤U := by rw [← hU]; positivity
  have hU1 : U<27556 := by
    rw [← hU]
    nlinarith [mul_pos (show 0<Z+166 by linarith) (show 0<166-Z by linarith)]
  have hA : A<0 := by
    dsimp [A]
    nlinarith [mul_nonneg hU0 (show 0≤5310000-U by linarith)]
  have hB : 0<B := by dsimp [B]; linarith
  have hf : (A-Z*B)*(A+Z*B)=0 := by
    rw [← hU] at hcert
    linear_combination hcert
  have he : A-Z*B=0 := (mul_eq_zero.mp hf).resolve_right
    (add_neg hA (mul_neg_of_neg_of_pos (by linarith : Z<0) hB)).ne
  change m13 Z=0
  unfold m13
  dsimp only [A,B] at he
  rw [← hU] at he
  linear_combination he

set_option maxHeartbeats 0 in
theorem actual_root : m13 (trace k13)=0 := by
  let b := Real.sqrt (13/5:ℝ)
  let a := b/13
  have hb : 0<b := Real.sqrt_pos.2 (by norm_num)
  have hb2 : b^2=13/5 := Real.sq_sqrt (by norm_num)
  have ha : 0<a := by dsimp [a]; positivity
  have h5a : 0<5*a := by positivity
  have h5b : 0<5*b := by positivity
  have h13 : 13*a=b := by dsimp [a]; ring
  have h65 : 65*a=5*b := by dsimp [a]; ring
  have ha2 : 65*a^2=1 := by dsimp [a]; nlinarith only [hb2]
  have hInv1 : 1/a=5*b := by
    dsimp [a]
    field_simp [hb.ne'] <;> nlinarith only [hb2]
  have hInv2 : 1/(5*a)=b := by
    dsimp [a]
    field_simp [hb.ne'] <;> nlinarith only [hb2]
  have hF1 := AlgebraicReciprocity.F_inversion a ha
  have hF2 := AlgebraicReciprocity.F_inversion (5*a) h5a
  rw [hInv1] at hF1
  rw [hInv2] at hF2
  let P := AlgebraicReciprocity.F a/AlgebraicReciprocity.F b
  let Q := AlgebraicReciprocity.F (5*a)/AlgebraicReciprocity.F (5*b)
  have hFa := AlgebraicReciprocity.F_pos ha
  have hFb := AlgebraicReciprocity.F_pos hb
  have hF5a := AlgebraicReciprocity.F_pos h5a
  have hF5b := AlgebraicReciprocity.F_pos h5b
  have hP : 0<P := div_pos hFa hFb
  have hQ : 0<Q := div_pos hF5a hF5b
  have hsa : 0<Real.sqrt a := Real.sqrt_pos.2 ha
  have hs5a : 0<Real.sqrt (5*a) := Real.sqrt_pos.2 h5a
  have hs5 : 0<Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs13 : 0<Real.sqrt (13:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hden : Real.sqrt 13*(Real.sqrt (5*a)*Real.sqrt a)=1 := by
    let x := Real.sqrt 13*(Real.sqrt (5*a)*Real.sqrt a)
    have hx : 0<x := by dsimp [x]; positivity
    have hx2 : x^2=1 := by
      dsimp [x]
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤13),
        Real.sq_sqrt h5a.le,Real.sq_sqrt ha.le]
      nlinarith only [ha2]
    have hf : (x-1)*(x+1)=0 := by linear_combination hx2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
      (ne_of_gt (add_pos hx (by norm_num))))
  have hpq : P*Q=Real.sqrt 13 := by
    calc
      _ = 1/(Real.sqrt (5*a)*Real.sqrt a) := by
        dsimp [P,Q]
        rw [hF1,hF2]
        field_simp [hsa.ne',hs5a.ne',hFa.ne',hF5a.ne'] <;> ring
      _ = _ := (div_eq_iff (mul_ne_zero hs5a.ne' hsa.ne')).2 hden.symm
  have h := real_identity a ha
  rw [h13,h65] at h
  have hpoly := ratio_poly (AlgebraicReciprocity.F a) (AlgebraicReciprocity.F (5*a)) (AlgebraicReciprocity.F b) (AlgebraicReciprocity.F (5*b)) hFb.ne' hF5b.ne' h
  change P*Q^7-P^7*Q-169*P^2*Q^2+65*P^2*Q^4-10*P^2*Q^6+
      65*P^4*Q^2-30*P^4*Q^4+5*P^4*Q^6-10*P^6*Q^2+
      5*P^6*Q^4-P^6*Q^6=0 at hpoly
  let y := Q/P
  let v := P/Q
  have hy : 0<y := div_pos hQ hP
  have hv : 0<v := div_pos hP hQ
  have hyv : y*v=1 := by
    dsimp [y,v]
    field_simp [hP.ne',hQ.ne'] <;> ring
  have hn := normalized P Q hP hQ hpq hpoly
  have hA2 : AlgebraicReciprocity.A b ^ 2 = Real.sqrt 5*y := by
    dsimp [AlgebraicReciprocity.A,y,Q,P]
    rw [hF1,hF2,Real.sqrt_mul (by norm_num : (0:ℝ)≤5)]
    field_simp [hsa.ne',hs5.ne',hFa.ne',hF5a.ne'] <;> ring
  have hky : k13=5*Real.sqrt 5*y^3 := by
    change AlgebraicReciprocity.A b ^ 6 = _
    rw [show (6:ℕ)=2*3 by decide,pow_mul,hA2,mul_pow,
      show Real.sqrt (5:ℝ)^3=5*Real.sqrt 5 by
        rw [pow_succ,Real.sq_sqrt (by norm_num)]]
  exact root_of_quartic y v hy hv hyv hky (quartic y v hy hv hyv hn hky)

end Level65


/-- The K value equality via modular polynomial m13. -/
theorem K13_value : K (Real.sqrt (13/5)) = A1sq^3 :=
  CM24KReduction.K13_value_of_trace_unique
    Level65.actual_root K13_candidate_root m13_unique
    k13_actual_interval K13_candidate_interval k13_actual_branch K13_candidate_trace_and_branch.2.2

/-- Entry 2.4.4: the approximants of `S(q₀)` converge, and the fifth power of the
limit is the printed value. -/
theorem entry_2_4_4 : ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s ^ 5 = value :=
  entry_2_4_4_of_K K13_value

/-- Entry 2.4.4 for the limit value `S(q₀)`. -/
theorem entry_2_4_4_value : S q₀ ^ 5 = value := by
  obtain ⟨s, hs, h5⟩ := entry_2_4_4
  rw [S_eq_of_tendsto hs, h5]

end RNotes.PartI.Chapter02.Entry_2_4_4


