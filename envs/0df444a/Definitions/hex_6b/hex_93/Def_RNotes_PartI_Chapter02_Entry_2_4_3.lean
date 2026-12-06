-- Prove2me | Definitions.hex_6b.hex_93.Def_RNotes_PartI_Chapter02_Entry_2_4_3
-- name    : RNotes_PartI_Chapter02_Entry_2_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:09:25.533202+00:00
-- url     : https://prove2.me/theorems/6b93c858-a6f1-5e72-a08e-06efff20dfa9
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_4_3
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 68 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_4_3 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core
import Definitions.hex_d9.hex_6c.Def_RNotes_PartI_Chapter02_CM24Values
import Definitions.hex_14.hex_3d.Def_RNotes_PartI_Chapter02_CM24KReduction
import Definitions.hex_9c.hex_b3.Def_RNotes_PartI_Chapter02_CM24New
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.4.3

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 73
(one-based PDF page 83).
Candidate: `AB-LN-P1-C02-ENTRY-02.04.03-P01`.

Verbatim (rendered page read by eye):

    Entry 2.4.3 (p. 210). If
      A_1'^2 = (√(3√5 + 7) - √(3√5 - 1)) / (√(9√5 + 27) - √(9√5 + 19)) · √5
    and 2c = A_1'^6 - 11, then
      S^5(e^{-π√(11/5)}) = √(c^2 + 1) - c.

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q)^5 - RHS = 2.4e-40`.  Verdict: TRUE.

The statement asserts that the continued fraction converges and that the fifth
power of its value is the printed number; the equation for `S` follows
(`entry_2_4_3_value`).

Proof: Via the modular polynomial m11 for level 11. The K value at a = sqrt(11/5)
is A1sq^3 where A1sq is the radical expression above. This is proved by showing
both traces satisfy m11(Z) = 0 in the interval (-113, -112), and using trace
injectivity.
-/

namespace RNotes.PartI.Chapter02.Entry_2_4_3

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.CM24Core
open RNotes.PartI.Chapter02.CM24KReduction
open RNotes.PartI.Chapter02.CM24New
local notation "K" => AlgebraicReciprocity.K

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt (11 / 5))

/-- `c`, defined by `2c = A_1'^6 - 11`. -/
noncomputable def c : ℝ := (A1sq ^ 3 - 11) / 2

/-- The printed value of `S^5`. -/
noncomputable def value : ℝ :=
  Real.sqrt (c ^ 2 + 1) - c

/-- Entry 2.4.3 conditional on the K value. -/
theorem entry_2_4_3_of_K (hK : K (Real.sqrt (11/5)) = A1sq^3) :
    ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s^5=value := by
  have hp : 0 < Real.sqrt (11/5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  simpa only [AlgebraicReciprocity.q, q₀, value, c, CM24Core.radical]
    using CM24Core.entry_of_K (Real.sqrt (11/5)) (A1sq^3) hp hK


namespace K11Proof

open Filter UpperHalfPlane
open scoped BigOperators Topology
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
  (eulerDisk643 hasSum_qPochInfPS_complex643 hasSum_coeff_mul643)
open RNotesQseries.PartIV.Ch19
  (qPochInfPS coeff_qPochInfPS_eq_coeff_finite_product_of_lt)

noncomputable section

-- Each row gives four nonnegative eta exponents, the q-shift, and
-- the integer multiplier. All rows have weight eight and level 55.
private structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  sh : ℕ
  w : ℤ

private def row : Fin 17 → Row :=
  ![⟨1,11,3,1,6,22⟩,
    ⟨7,1,7,1,6,-22⟩,
    ⟨1,7,7,1,7,-121⟩,
    ⟨6,6,2,2,7,-11⟩,
    ⟨1,3,11,1,8,242⟩,
    ⟨6,2,6,2,8,-66⟩,
    ⟨11,1,1,3,8,2⟩,
    ⟨5,3,5,3,10,-220⟩,
    ⟨4,4,4,4,12,-770⟩,
    ⟨3,5,3,5,14,-1100⟩,
    ⟨2,6,2,6,16,-1034⟩,
    ⟨2,2,6,6,17,-1331⟩,
    ⟨7,1,1,7,17,-121⟩,
    ⟨1,7,1,7,18,-1980⟩,
    ⟨3,1,1,11,26,2662⟩,
    ⟨0,12,2,2,8,-35⟩,
    ⟨2,2,0,12,28,-4235⟩]

private def exps (i : Fin 17) (d : ℕ) : ℤ :=
  if d=1 then (row i).a else if d=5 then (row i).b else
    if d=11 then (row i).c else if d=55 then (row i).d else 0

private lemma div55 : (55:ℕ).divisors = {1,5,11,55} := by decide

private lemma row_weight (i : Fin 17) :
    (row i).a+(row i).b+(row i).c+(row i).d=16 := by
  fin_cases i <;> decide

private lemma row_shift (i : Fin 17) :
    (row i).a+5*(row i).b+11*(row i).c+55*(row i).d=24*(row i).sh := by
  fin_cases i <;> decide

private lemma row_ab (i : Fin 17) :
    (row i).a+(row i).b=4*(((row i).a+(row i).b)/4) := by
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma criterion (i : Fin 17) : EtaQuotientCriterion 55 (exps i) 8 := by
  refine ⟨by decide,by decide,?_,⟨4,by norm_num⟩,?_,?_,?_,?_⟩
  · apply (etaQuotientWeight_eq_iff 55 (exps i) 8).2
    rw [div55]
    fin_cases i <;> decide +kernel
  · unfold etaInfinityNumerator
    rw [div55]
    fin_cases i <;> decide +kernel
  · unfold etaZeroNumerator
    rw [div55]
    fin_cases i <;> decide +kernel
  · refine ⟨(5:ℚ)^(((row i).b+(row i).d)/2) *
      (11:ℚ)^(((row i).c+(row i).d)/2),?_⟩
    unfold etaCharacterArgument
    rw [div55]
    fin_cases i <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold exps
    split_ifs <;> positivity

private def mono {T : Type*} [Monoid T] (i : Fin 17) (A B C D : T) : T :=
  A^(row i).a*B^(row i).b*C^(row i).c*D^(row i).d

private lemma eta_as_mono (i : Fin 17) (z : ℂ) :
    etaQuotient 55 (exps i) z =
      mono i (ModularForm.eta ((1:ℂ)*z)) (ModularForm.eta ((5:ℂ)*z))
        (ModularForm.eta ((11:ℂ)*z)) (ModularForm.eta ((55:ℂ)*z)) := by
  unfold etaQuotient exps mono
  rw [div55]
  norm_num [Finset.prod_insert,zpow_natCast] <;> ring

private lemma row_phase (i : Fin 17) (u A B C D : ℂ) :
    mono i (u*A) (u^5*B) (u^11*C) (u^55*D) =
      u^(24*(row i).sh)*mono i A B C D := by
  unfold mono
  simp only [mul_pow,← pow_mul]
  rw [← row_shift i]
  simp only [pow_add]
  ring

private def qp55 (z : ℂ) : ℂ := Function.Periodic.qParam 1 z

private lemma qp_exp (z : ℂ) :
    qp55 z = Complex.exp (2*(Real.pi:ℂ)*Complex.I*z) := by
  simp [qp55,Function.Periodic.qParam]

private lemma qp_norm (z : ℍ) : ‖qp55 (z:ℂ)‖<1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos

private def phase55 (z : ℂ) : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I*z/12)

private lemma phase24 (z : ℂ) : phase55 z^24=qp55 z := by
  rw [qp_exp]
  unfold phase55
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=phase55 z^d*eulerDisk643 (qp55 z^d) := by
  have hp : Complex.exp ((Real.pi:ℂ)*Complex.I*((d:ℂ)*z)/12)=phase55 z^d := by
    unfold phase55
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=qp55 z^d := by
    rw [qp_exp,← Complex.exp_nsmul]
    unfold EtaProductPhase.q
    congr 1
    simp [nsmul_eq_mul] <;> ring
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq] <;> rfl

private lemma eta_value (i : Fin 17) (z : ℍ) :
    etaQuotient 55 (exps i) (z:ℂ)=
      qp55 (z:ℂ)^(row i).sh *
        mono i (eulerDisk643 (qp55 (z:ℂ))) (eulerDisk643 (qp55 (z:ℂ)^5))
          (eulerDisk643 (qp55 (z:ℂ)^11)) (eulerDisk643 (qp55 (z:ℂ)^55)) := by
  have h1 := eta_scale 1 (z:ℂ)
  have h5 := eta_scale 5 (z:ℂ)
  have h11 := eta_scale 11 (z:ℂ)
  have h55 := eta_scale 55 (z:ℂ)
  simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h5 h11 h55
  rw [eta_as_mono,h1,h5,h11,h55]
  simp only [pow_one]
  rw [row_phase,pow_mul,phase24]

private def eps (d : ℕ) : PowerSeries ℂ :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS ℂ) else 1

private def rowPS (i : Fin 17) : PowerSeries ℂ :=
  PowerSeries.X^(row i).sh*(eps 1)^(row i).a*(eps 5)^(row i).b*
    (eps 11)^(row i).c*(eps 55)^(row i).d

private def Realizes (p : PowerSeries ℂ) (q v : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) v

private lemma real_mul {p r : PowerSeries ℂ} {q A B : ℂ}
    (hp : Realizes p q A) (hr : Realizes r q B) : Realizes (p*r) q (A*B) :=
  hasSum_coeff_mul643 p r q A B hp hr

private lemma real_X (q : ℂ) (n : ℕ) : Realizes (PowerSeries.X^n) q (q^n) := by
  unfold Realizes
  have h := hasSum_single
    (f := fun m : ℕ => ((PowerSeries.X:PowerSeries ℂ)^n).coeff m*q^m)
    n (fun m hm => by simp [PowerSeries.coeff_X_pow,hm])
  simpa [PowerSeries.coeff_X_pow] using h

private lemma real_pow {p : PowerSeries ℂ} {q A : ℂ}
    (hp : Realizes p q A) (n : ℕ) : Realizes (p^n) q (A^n) := by
  induction n with
  | zero => simpa only [pow_zero] using real_X q 0
  | succ n ih => simpa only [pow_succ] using real_mul ih hp

private lemma real_eps (d : ℕ) (hd : d≠0) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (eps d) q (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  let g : ℕ → ℕ := fun n => d*n
  have hi : Function.Injective g := fun a b h => mul_left_cancel₀ hd h
  have hout : ∀ n ∉ Set.range g, (eps d).coeff n*q^n=0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    simp only [eps,dif_pos hd,PowerSeries.coeff_expand,if_neg hnd,zero_mul]
  unfold Realizes
  apply (hi.hasSum_iff hout).mp
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  convert h using 1
  funext n
  change (eps d).coeff (d*n)*q^(d*n)=(qPochInfPS ℂ).coeff n*(q^d)^n
  rw [eps,dif_pos hd,PowerSeries.coeff_expand_mul,pow_mul]

private lemma real_row (i : Fin 17) (q : ℂ) (hq : ‖q‖<1) :
    Realizes (rowPS i) q
      (q^(row i).sh*mono i (eulerDisk643 q) (eulerDisk643 (q^5))
        (eulerDisk643 (q^11)) (eulerDisk643 (q^55))) := by
  unfold rowPS mono
  have h := real_mul (real_mul (real_mul (real_mul
    (real_X q (row i).sh)
    (real_pow (real_eps 1 (by decide) q hq) (row i).a))
    (real_pow (real_eps 5 (by decide) q hq) (row i).b))
    (real_pow (real_eps 11 (by decide) q hq) (row i).c))
    (real_pow (real_eps 55 (by decide) q hq) (row i).d)
  simpa only [pow_one,mul_assoc] using h

-- Truncated formal coefficients: the finite Euler factors have exactly
-- the same first 49 coefficients as the expanded infinite Euler series.
private def Agree (p r : PowerSeries ℂ) : Prop :=
  ∀ n ≤ 48, p.coeff n=r.coeff n

private lemma agree_refl (p : PowerSeries ℂ) : Agree p p := by
  intro n hn
  rfl

private lemma agree_mul {p r p' r' : PowerSeries ℂ}
    (hp : Agree p p') (hr : Agree r r') : Agree (p*r) (p'*r') := by
  intro n hn
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤n := by have := Finset.mem_range.mp hj; omega
  rw [hp j (hj'.trans hn),hr (n-j) ((Nat.sub_le n j).trans hn)]

private lemma agree_pow {p r : PowerSeries ℂ} (h : Agree p r) (m : ℕ) :
    Agree (p^m) (r^m) := by
  induction m with
  | zero => simpa only [pow_zero] using agree_refl (1:PowerSeries ℂ)
  | succ m ih => simpa only [pow_succ] using agree_mul ih h

private def finiteE (d N : ℕ) : PowerSeries ℂ :=
  ∏ j ∈ Finset.range N, ((1:PowerSeries ℂ)-PowerSeries.X^(d*(j+1)))

private lemma eps_agree (d : ℕ) (hd : d≠0) :
    Agree (eps d) (finiteE d (48/d+1)) := by
  have he : PowerSeries.expand d hd (finiteE 1 (48/d+1)) =
      finiteE d (48/d+1) := by
    simp only [finiteE,map_prod,map_sub,map_one,map_pow,
      PowerSeries.expand_X,one_mul,← pow_mul]
  intro n hn
  simp only [eps,dif_pos hd,← he,PowerSeries.coeff_expand]
  split_ifs with h
  · have hlt : n/d<48/d+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hn)
    simpa only [finiteE,one_mul] using
      coeff_qPochInfPS_eq_coeff_finite_product_of_lt ℂ (n/d) (48/d+1) hlt
  · rfl

private def rowFinite (i : Fin 17) : PowerSeries ℂ :=
  PowerSeries.X^(row i).sh*(finiteE 1 (48/1+1))^(row i).a*
    (finiteE 5 (48/5+1))^(row i).b*(finiteE 11 (48/11+1))^(row i).c*
    (finiteE 55 (48/55+1))^(row i).d

private lemma row_agree (i : Fin 17) : Agree (rowPS i) (rowFinite i) :=
  agree_mul (agree_mul (agree_mul (agree_mul
    (agree_refl (PowerSeries.X^(row i).sh))
    (agree_pow (eps_agree 1 (by decide)) _))
    (agree_pow (eps_agree 5 (by decide)) _))
    (agree_pow (eps_agree 11 (by decide)) _))
    (agree_pow (eps_agree 55 (by decide)) _)

-- Kernel-checked finite integer vector calculation. A step is multiplication
-- by 1-X^d, with truncation after coefficient 48.
private def seed (m : ℕ) : List ℤ :=
  (List.range 49).map (fun n => if n=m then 1 else 0)

private def step (v : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) v (List.replicate d 0 ++ v)

private def Rep (v : List ℤ) (p : PowerSeries ℂ) : Prop :=
  ∀ n ≤ 48, ∃ z : ℤ, v[n]? = some z ∧ (z:ℂ)=p.coeff n

private lemma seed_correct (m : ℕ) : Rep (seed m) (PowerSeries.X^m) := by
  intro n hn
  refine ⟨if n=m then 1 else 0,?_,?_⟩
  · simp only [seed,List.getElem?_map,List.getElem?_range
      (Nat.lt_succ_of_le hn),Option.map_some]
  · rw [PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num

private lemma step_correct {v : List ℤ} {p : PowerSeries ℂ}
    (h : Rep v p) (d : ℕ) : Rep (step v d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  obtain ⟨a,ha,hpa⟩ := h n hn
  by_cases hd : d≤n
  · obtain ⟨b,hb,hpb⟩ := h (n-d) ((Nat.sub_le n d).trans hn)
    have hs : (List.replicate d (0:ℤ) ++ v)[n]? = some b := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),List.length_replicate]
      exact hb
    refine ⟨a-b,?_,?_⟩
    · rw [step,List.getElem?_zipWith,ha,hs] <;> rfl
    · push_cast
      rw [hpa,hpb]
      simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_pos hd]
  · have hlt : n<d := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0:ℤ) ++ v)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    refine ⟨a,?_,?_⟩
    · rw [step,List.getElem?_zipWith,ha,hs]
      simp
    · rw [hpa]
      simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',
        if_neg hd,sub_zero]

private def eVec (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => step (eVec d N v) (d*(N+1))

private lemma eVec_correct (d N : ℕ) {v : List ℤ} {p : PowerSeries ℂ}
    (h : Rep v p) : Rep (eVec d N v) (p*finiteE d N) := by
  induction N with
  | zero => simpa [eVec,finiteE] using h
  | succ N ih =>
    simpa only [eVec,finiteE,Finset.prod_range_succ,mul_assoc] using
      step_correct ih (d*(N+1))

private def pVec (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | r+1,v => eVec d (48/d+1) (pVec d r v)

private lemma pVec_correct (d r : ℕ) {v : List ℤ} {p : PowerSeries ℂ}
    (h : Rep v p) : Rep (pVec d r v) (p*(finiteE d (48/d+1))^r) := by
  induction r with
  | zero => simpa [pVec] using h
  | succ r ih =>
    simpa only [pVec,pow_succ,mul_assoc] using eVec_correct d (48/d+1) ih

private def rowVec (i : Fin 17) : List ℤ :=
  pVec 55 (row i).d (pVec 11 (row i).c
    (pVec 5 (row i).b (pVec 1 (row i).a (seed (row i).sh))))

private lemma row_rep (i : Fin 17) : Rep (rowVec i) (rowFinite i) :=
  pVec_correct 55 _ (pVec_correct 11 _ (pVec_correct 5 _
    (pVec_correct 1 _ (seed_correct _))))

private def expected : Fin 17 → List ℤ :=
  ![[0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, -10, 11, 12, 0, 0, 33, -47, -53, 3, 0, -12, 85, 77, -36, 0, -154, 11, 144, 168, 0, 220, -337, -605, -330, 0, 286, 594, 341, -31, -5, -501, -154, 1009, 1270, 55, -711, -968, -880],
    [0, 0, 0, 0, 0, 0, 1, -7, 14, 7, -49, 20, 42, 27, -56, -84, 76, -56, 120, 56, -43, 119, -280, -321, -287, 848, 854, -287, -329, -896, -615, -552, 1176, 1540, 1365, 1036, -3794, -3381, -813, 3780, 2520, 793, 3521, -4284, -3640, -4152, -638, 4879, 5753],
    [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, -6, 7, 8, 0, 0, 7, -21, -15, 7, 0, 20, 35, -35, -56, 0, -35, 0, 155, 140, -14, -42, -160, -119, 0, 112, 49, 203, -196, -490, -315, 117, 267, 400, 448, 245, 33, -287],
    [0, 0, 0, 0, 0, 0, 0, 1, -6, 9, 10, -30, -6, 47, -12, -60, 110, 27, -176, -110, 162, 130, -60, 315, 80, -526, -810, 125, 290, 860, 1420, -39, -1012, -2220, -1084, -515, 2522, 3209, 1858, -1696, -4360, -1720, -1818, 3987, 3360, 3833, -850, -5417, -5032],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, -2, 3, 4, 0, 0, -3, -11, 7, 11, 0, 4, 17, -35, -44, 0, 8, 33, 50, 0, -44, 0, -43, -41, 154, 176, -12, -84, -125, -121, -121, 47, 0, 163, -22, -253, -218],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -6, 9, 10, -30, -2, 23, 24, -20, -10, 17, -76, -8, 26, 110, 124, 37, -260, -414, 130, 168, 268, 395, 350, -439, -1230, -343, -36, 1219, 1536, 168, -974, -1510, -506, -1476, 1182, 3180, 1588, -757, -2488, -908],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -11, 44, -55, -110, 373, -132, -506, 110, 605, 912, -1916, -473, 1166, -605, 2244, 332, -935, -4334, -715, 3003, 1003, 6390, 4125, -4884, -24485, 3432, 11694, 7359, 18546, -5577, 1111, -36420, -9216, 1694, 1992, 45010, 25663, -6217, -46123, 13002],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -5, 5, 10, -15, -9, 10, 10, -15, 25, 27, -35, -55, -45, 30, 63, 170, 10, -125, -95, -215, -150, 170, 615, 210, -214, -355, -580, -215, 270, 820, 485, 355, -455, -1590, -547, 330, 1150, 180],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -4, 2, 8, -5, -8, 6, 0, -23, 20, 32, 12, -22, -32, -42, -44, 58, 68, 100, 52, -68, -256, -140, 144, 125, 208, 146, -72, -406, -360, 6, 248, 640, 248, -138, -316, -298],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 0, 5, 0, -5, 8, 0, -25, 0, 14, 17, 9, 25, -15, -46, -50, -24, 50, 75, 85, -54, -60, -75, -75, 29, 196, 195, -45, -150, -250, -133, 36, 55, 210],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 2, 1, -4, 10, 6, -14, -8, -2, -8, -5, 34, 20, 18, -28, -30, -22, 0, 25, 32, 41, -44, -75, -106, 39, 78, 100, 94, 14, -22, -77],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 2, 1, 0, 2, 2, -6, -4, -4, 0, 13, 10, -6, -10, 0, -14, -10, 32, 30, 14, -28, -30, -36, -6, 27, 0, 38, 18, -28, -70],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -7, 14, 7, -49, 20, 42, 27, -56, -84, 76, -50, 78, 140, -1, -175, -160, -69, -125, 512, 350, 169, -638, -365, 99, -621, 567, 400, 573, 43, -218, -525],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, -6, 7, 8, 0, 0, 7, -15, -21, 1, 0, 20, -1, 7, -8, 0, -35, 42, 56, 23, 1, -42, -40, -71, -21, -8, 49],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 0, 5, 0, -1, -4, 0, -5, 0, 8, 9, 3, -5, -5, -20, 8, 4, 0, 5, 2, 5, -11],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -12, 0, 0, 0, 0, 54, -2, 0, 0, 0, -88, 24, 0, 0, 0, -99, -108, -1, 0, 0, 540, 176, 12, 0, 0, -418, 198, -54, 2, 0, -648, -1080, 88, -24, 0, 594],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 2, 1, 0, 2, 2, -6, -4, -4, 6, 1, 4, 6, -4, 0, -2, 2, -4, 6]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma row_vec_eq (i : Fin 17) : rowVec i = expected i := by
  fin_cases i <;> decide +kernel

private def tabCoeff (i : Fin 17) (n : ℕ) : ℤ :=
  ((expected i)[n]?).getD 0

private lemma row_coeff (i : Fin 17) (n : ℕ) (hn : n≤48) :
    (rowPS i).coeff n=(tabCoeff i n:ℂ) := by
  obtain ⟨z,hz,hzc⟩ := row_rep i n hn
  rw [row_vec_eq i] at hz
  have ht : tabCoeff i n=z := by
    unfold tabCoeff
    rw [hz]
    rfl
  rw [row_agree i n hn,ht]
  exact hzc.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma table_sum_zero (n : Fin 49) :
    ∑ i : Fin 17, (row i).w*tabCoeff i n.val = 0 := by
  fin_cases n <;> decide +kernel

-- Actual analytic modularity, actual analytic q-expansion, then Sturm.
set_option maxHeartbeats 8000000 in
private theorem eta_identity (z : ℍ) :
    ∑ i : Fin 17, ((row i).w:ℂ)*etaQuotient 55 (exps i) (z:ℂ) = 0 := by
  classical
  choose F hF using fun i : Fin 17 =>
    etaQuotientModularCriterion 55 (exps i) 8 (criterion i)
  let G : ModularForm (Gamma0Real 55) 8 :=
    ∑ i : Fin 17, ((row i).w:ℂ) • F i
  have hp := gamma0_one_mem_strictPeriods 55
  let Q := ModularForm.qExpansionAddHom (Γ := Gamma0Real 55)
    (by norm_num : (0:ℝ)<1) hp 8
  have hFq (i : Fin 17) : UpperHalfPlane.qExpansion 1 (F i)=rowPS i := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique (f := F i)
      (c := fun m => (rowPS i).coeff m) (by norm_num : (0:ℝ)<1) hp ?_ n
    intro t
    rw [hF i t,eta_value]
    simpa only [Realizes,smul_eq_mul,qp55] using real_row i _ (qp_norm t)
  have hGexp : gamma0QExpansion G =
      ∑ i : Fin 17, ((row i).w:ℂ) • rowPS i := by
    change Q (∑ i : Fin 17, ((row i).w:ℂ) • F i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change UpperHalfPlane.qExpansion 1 (((row i).w:ℂ) • F i)=_
    rw [ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1) hp,hFq]
  have hz : G=0 := by
    apply sturm_theorem 55 8 (by decide)
    intro n hn
    have hb : SturmBound 55 8=48 := by decide +kernel
    rw [hb] at hn
    rw [hGexp,map_sum]
    simp only [PowerSeries.coeff_smul,smul_eq_mul,row_coeff _ n hn]
    exact_mod_cast table_sum_zero ⟨n,by omega⟩
  let evalZ : ModularForm (Gamma0Real 55) 8 →+ ℂ :=
    { toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg evalZ hz
  change evalZ (∑ i : Fin 17, ((row i).w:ℂ) • F i)=0 at he
  rw [map_sum] at he
  calc
    _ = ∑ i : Fin 17, evalZ (((row i).w:ℂ) • F i) := by
      apply Finset.sum_congr rfl
      intro i hi
      change ((row i).w:ℂ)*etaQuotient 55 (exps i) (z:ℂ)=
        ((row i).w:ℂ)*F i z
      rw [hF i z]
    _ = 0 := he

-- Specialization on the half-integer vertical line, retaining the eta
-- phase, rather than taking absolute values of a sum.
private lemma euler_cast (x : ℝ) (hx : |x|<1) :
    EtaProductPhase.eulerProduct (x:ℂ)=(qPochR x x:ℂ) := by
  have hm := (qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    _ = ∏' n : ℕ, Complex.ofRealHom (1-x*x^n) := by
      unfold EtaProductPhase.eulerProduct
      apply tprod_congr
      intro n
      simp only [Complex.ofRealHom_eq_coe,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_mul,Complex.ofReal_pow,pow_succ] <;> ring
    _ = _ := hm.symm

private def cmPhase : ℂ := Complex.exp ((Real.pi:ℂ)*Complex.I/24)

private lemma cmPhase24 : cmPhase^24=(-1:ℂ) := by
  unfold cmPhase
  rw [← Complex.exp_nsmul]
  rw [show (24:ℕ) • ((Real.pi:ℂ)*Complex.I/24) =
    (Real.pi:ℂ)*Complex.I by norm_num [nsmul_eq_mul] <;> ring]
  exact Complex.exp_pi_mul_I

private lemma eta_cm_phase (d : ℕ) (hd : d=1 ∨ d=5 ∨ d=11 ∨ d=55)
    (b : ℝ) (hb : 0<b) :
    ModularForm.eta ((d:ℂ)*AlgebraicReciprocity.tau b) =
      cmPhase^d*(AlgebraicReciprocity.F ((d:ℝ)*b):ℂ) := by
  have hd0 : 0<d := by omega
  have hdb : 0<(d:ℝ)*b := mul_pos (by exact_mod_cast hd0) hb
  have harg : 2*(Real.pi:ℂ)*Complex.I*((d:ℂ)*AlgebraicReciprocity.tau b) =
      (d:ℂ)*((Real.pi:ℂ)*Complex.I)+((-Real.pi*((d:ℝ)*b):ℝ):ℂ) := by
    unfold AlgebraicReciprocity.tau
    push_cast
    calc
      _ = (d:ℂ)*((Real.pi:ℂ)*Complex.I)+
          (Real.pi:ℂ)*(d:ℂ)*(b:ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hunit : Complex.exp ((d:ℂ)*((Real.pi:ℂ)*Complex.I))=(-1:ℂ) := by
    calc
      _ = (Complex.exp ((Real.pi:ℂ)*Complex.I))^d := by
        rw [← Complex.exp_nsmul,nsmul_eq_mul]
      _ = _ := by
        rw [Complex.exp_pi_mul_I]
        rcases hd with rfl|rfl|rfl|rfl <;> norm_num
  have hq : EtaProductPhase.q ((d:ℂ)*AlgebraicReciprocity.tau b) =
      ((-(AlgebraicReciprocity.q ((d:ℝ)*b)) : ℝ):ℂ) := by
    unfold EtaProductPhase.q AlgebraicReciprocity.q
    rw [harg,Complex.exp_add,hunit,← Complex.ofReal_exp]
    push_cast <;> ring
  have he : (Real.pi:ℂ)*Complex.I*((d:ℂ)*AlgebraicReciprocity.tau b)/12 =
      (d:ℂ)*((Real.pi:ℂ)*Complex.I/24)+((-Real.pi*((d:ℝ)*b)/24:ℝ):ℂ) := by
    unfold AlgebraicReciprocity.tau
    push_cast
    calc
      _ = (d:ℂ)*((Real.pi:ℂ)*Complex.I/24)+
          (Real.pi:ℂ)*(d:ℂ)*(b:ℂ)*(Complex.I*Complex.I)/24 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hphase : Complex.exp ((Real.pi:ℂ)*Complex.I*
      ((d:ℂ)*AlgebraicReciprocity.tau b)/12) =
      cmPhase^d*(Real.exp (-Real.pi*((d:ℝ)*b)/24):ℂ) := by
    rw [he,Complex.exp_add,← Complex.ofReal_exp]
    unfold cmPhase
    rw [← Complex.exp_nsmul,nsmul_eq_mul]
  have hx : |-(AlgebraicReciprocity.q ((d:ℝ)*b))|<1 := by
    rw [abs_neg,abs_of_pos (CM24Core.nome_pos _)]
    exact CM24Core.nome_lt_one _ hdb
  have hp := euler_cast (-(AlgebraicReciprocity.q ((d:ℝ)*b))) hx
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hphase,hq,hp]
  unfold AlgebraicReciprocity.F f
  push_cast <;> ring

private lemma eta_cm_value (b : ℝ) (hb : 0<b) (i : Fin 17) :
    etaQuotient 55 (exps i) (AlgebraicReciprocity.tau b)=
      (-1:ℂ)^(row i).sh *
      mono i (AlgebraicReciprocity.F b:ℂ) (AlgebraicReciprocity.F (5*b):ℂ)
        (AlgebraicReciprocity.F (11*b):ℂ) (AlgebraicReciprocity.F (55*b):ℂ) := by
  have h1 := eta_cm_phase 1 (by decide) b hb
  have h5 := eta_cm_phase 5 (by decide) b hb
  have h11 := eta_cm_phase 11 (by decide) b hb
  have h55 := eta_cm_phase 55 (by decide) b hb
  simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h5 h11 h55
  rw [eta_as_mono,h1,h5,h11,h55]
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul,pow_one]
  rw [row_phase,pow_mul,cmPhase24]

private lemma eta_cm_identity (b : ℝ) (hb : 0<b) :
    ∑ i : Fin 17, ((row i).w:ℝ)*(-1:ℝ)^(row i).sh *
      mono i (AlgebraicReciprocity.F b) (AlgebraicReciprocity.F (5*b))
        (AlgebraicReciprocity.F (11*b)) (AlgebraicReciprocity.F (55*b)) = 0 := by
  have him : (AlgebraicReciprocity.tau b).im=b/2 := by
    unfold AlgebraicReciprocity.tau
    rw [show (1+(b:ℂ)*Complex.I)/2 =
      (1/2:ℂ)+((b/2:ℝ):ℂ)*Complex.I by push_cast; ring]
    norm_num [Complex.add_im,Complex.mul_im,Complex.div_im,Complex.normSq]
  let z : ℍ := ⟨AlgebraicReciprocity.tau b,by rw [him]; positivity⟩
  have h := eta_identity z
  change (∑ i : Fin 17, ((row i).w:ℂ)*
    etaQuotient 55 (exps i) (AlgebraicReciprocity.tau b))=0 at h
  simp_rw [eta_cm_value b hb] at h
  unfold mono at h ⊢
  apply Complex.ofReal_injective
  push_cast
  simpa only [mul_assoc] using h

-- Reduction of the seventeen CM monomials by s²=5 and t⁴=11/5.
private def spec (i : Fin 17) (s u : ℝ) : ℝ :=
  ((row i).w:ℝ)*(-1:ℝ)^(row i).sh *
    (5:ℝ)^((row i).a/2)*(11/5:ℝ)^(((row i).a+(row i).b)/4) *
    s^((row i).a%2)*u^((row i).b+(row i).c)

private lemma spec_row (s t u R : ℝ) (hs : s^2=5) (ht : t^4=11/5)
    (i : Fin 17) :
    ((row i).w:ℝ)*(-1:ℝ)^(row i).sh *
        mono i (s*t*R) (t*u*R) (u*R) R = R^16*spec i s u := by
  have hm : mono i (s*t*R) (t*u*R) (u*R) R =
      R^16*s^(row i).a*t^((row i).a+(row i).b)*u^((row i).b+(row i).c) := by
    unfold mono
    simp only [mul_pow,pow_add]
    rw [← row_weight i]
    simp only [pow_add]
    ring
  have hs' : s^(row i).a=(5:ℝ)^((row i).a/2)*s^((row i).a%2) := by
    calc
      _ = s^(2*((row i).a/2)+(row i).a%2) :=
        congrArg (fun n : ℕ => s^n) (by omega)
      _ = _ := by rw [pow_add,pow_mul,hs]
  have ht' : t^((row i).a+(row i).b)=(11/5:ℝ)^(((row i).a+(row i).b)/4) := by
    calc
      _ = t^(4*(((row i).a+(row i).b)/4)) :=
        congrArg (fun n : ℕ => t^n) (row_ab i)
      _ = _ := by rw [pow_mul,ht]
  rw [hm,hs',ht']
  unfold spec
  ring

set_option maxHeartbeats 8000000 in
private lemma spec_sum (s u : ℝ) :
    (∑ i : Fin 17, spec i s u) =
      (1331/125:ℝ)*u^2*((127*s-35)*(u^6)^2-
        (7150*s+12100)*u^6+15875*s-4375) := by
  norm_num [spec,row,Fin.sum_univ_succ] <;> ring

theorem actual_root : m11 (trace k11)=0 := by
  let a : ℝ := Real.sqrt (11/5)
  let b : ℝ := 1/(5*a)
  let s : ℝ := Real.sqrt 5
  let t : ℝ := Real.sqrt a
  let R := AlgebraicReciprocity.F (5*a)
  let u := AlgebraicReciprocity.A a
  have ha : 0<a := by dsimp [a]; positivity
  have ha2 : a^2=11/5 := Real.sq_sqrt (by norm_num)
  have hb : 0<b := by dsimp [b]; positivity
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0<s := by dsimp [s]; positivity
  have ht2 : t^2=a := Real.sq_sqrt ha.le
  have ht : t^4=11/5 := by
    calc
      _ = (t^2)^2 := by ring
      _ = _ := by rw [ht2,ha2]
  have hR : 0<R := AlgebraicReciprocity.F_pos (by positivity)
  have hu : 0<u := AlgebraicReciprocity.A_pos ha
  have h11 : 11*b=a := by
    dsimp [b]
    field_simp [ha.ne'] <;> nlinarith only [ha2]
  have h55 : 55*b=5*a := by linarith only [h11]
  have h5 : 5*b=1/a := by
    dsimp [b]
    field_simp [ha.ne'] <;> ring
  have hF : AlgebraicReciprocity.F a=u*R := by
    dsimp [u,R,AlgebraicReciprocity.A]
    field_simp [show AlgebraicReciprocity.F (5*a)≠0 from hR.ne'] <;> ring
  have hbF : AlgebraicReciprocity.F b=s*t*R := by
    dsimp [b,s,t,R]
    rw [AlgebraicReciprocity.F_inversion (5*a) (by positivity),
      Real.sqrt_mul (by norm_num : (0:ℝ)≤5) a]
  have h5F : AlgebraicReciprocity.F (5*b)=t*u*R := by
    rw [h5,AlgebraicReciprocity.F_inversion a ha,hF]
    dsimp [t]
    ring
  have h := eta_cm_identity b hb
  rw [hbF,h5F,h11,h55,hF] at h
  change (∑ i : Fin 17, ((row i).w:ℝ)*(-1:ℝ)^(row i).sh *
    mono i (s*t*R) (t*u*R) (u*R) R)=0 at h
  simp_rw [spec_row s t u R hs ht] at h
  rw [← Finset.mul_sum] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 16 hR.ne')
  rw [spec_sum] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num : (1331/125:ℝ)≠0) (pow_ne_zero 2 hu.ne'))
  have hs1 : 1<s := by
    by_contra! hn
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hn) (show 0≤1+s by positivity)]
  have hc : 0<127*s-35 := by linarith only [hs1]
  have hm : (127*s-35)*((125+45*s)/2)=7150*s+12100 := by
    nlinarith only [hs]
  have hquad0 : (127*s-35)*((u^6)^2-((125+45*s)/2)*u^6+125)=0 := by
    linear_combination hz' - u^6*hm
  have hquad := (mul_eq_zero.mp hquad0).resolve_left hc.ne'
  have hsum : u^6+125/u^6=(125+45*s)/2 := by
    apply mul_right_cancel₀ (pow_ne_zero 6 hu.ne')
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 6 hu.ne'),← pow_two]
    linear_combination hquad
  have htrace : trace k11=-(125+45*s)/2 := by
    change -(u^6+125/u^6)=_
    rw [hsum]
    ring
  rw [htrace]
  unfold m11
  nlinarith only [hs]

end

end K11Proof


/-- The K value equality via modular polynomial m11. -/
theorem K11_value : K (Real.sqrt (11/5)) = A1sq^3 :=
  CM24KReduction.K11_value_of_trace_unique
    K11Proof.actual_root K11_candidate_root m11_unique
    k11_actual_interval K11_candidate_interval k11_actual_branch K11_candidate_trace_and_branch.2

/-- Entry 2.4.3: the approximants of `S(q₀)` converge, and the fifth power of the
limit is the printed value. -/
theorem entry_2_4_3 : ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s ^ 5 = value :=
  entry_2_4_3_of_K K11_value

/-- Entry 2.4.3 for the limit value `S(q₀)`. -/
theorem entry_2_4_3_value : S q₀ ^ 5 = value := by
  obtain ⟨s, hs, h5⟩ := entry_2_4_3
  rw [S_eq_of_tendsto hs, h5]

end RNotes.PartI.Chapter02.Entry_2_4_3


