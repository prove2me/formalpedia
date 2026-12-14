-- Prove2me | Definitions.hex_fb.hex_56.Def_WSubmissionWeightedGlobalCountFrontendBudget
-- name    : WSubmissionWeightedGlobalCountFrontendBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:32:38.450758+00:00
-- url     : https://prove2.me/theorems/fb56a544-4171-58c3-9f81-42d0d77c44c0
-- title:
--   W module Submission.Weighted.Global.CountFrontendBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_2b.hex_00.Def_WSubmissionWeightedPreparedBudget
import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_dc.hex_df.Def_WSubmissionWeightedCountFrontend
import Definitions.hex_3a.hex_66.Def_WSubmissionWeightedGlobalTernaryOversizeDimensions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Modified for the 1.920279408184742852448318176341826334 bound. See the third-party attribution in README.md.
-- Handwritten weighted budget bridge, generated from checked local contracts.

/-! Budgets for the actual natural running-time functions of the physical
count frontend, including real near setup and frozen-query execution. -/
noncomputable section
namespace ThreeSum.WeightedGlobalCountFrontendBudget
open Filter Real Asymptotics
open TernaryJointType WeightedGlobalBank WeightedGlobalParameters WeightedGlobalDimensionBounds
open WeightedGlobalEntropyRates WeightedGlobalLocalParameters WeightedGlobalCoverScale WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalCoverCapParameters
open WeightedGlobalOversizeOverhead WeightedGlobalOversizeDimensions WeightedGlobalPrincipalDimensions
open LightWeightedNearPair
open scoped Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


def envelope (m j : ℕ) : ℝ :=
  Real.exp ((fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy)/z^3413539902549447179746663

theorem envelope_eq_new (m j : ℕ) : envelope m j=WeightedQueryBudget.envelope (j*m) := by
  have he : (fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy=
      (fixedLength (j*m) : ℝ)*WeightedCacheParameters.Qn := by
    unfold queryEntropy
    field_simp
  unfold envelope
  rw [he]
  rfl

theorem envelope_pos (m j : ℕ) : 0<envelope m j := by
  rw [envelope_eq_new]
  exact WeightedQueryBudget.envelope_pos _

theorem gibbs_expression {m j : ℕ} (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) :
    queryArg1^digitCount Q 1*queryArg2^digitCount Q 2/z^queryDeficit m j=envelope m j := by
  rw [envelope_eq_new,WeightedGlobalDimensionBounds.deficit_schedule]
  exact WeightedQueryBudget.gibbs_expression Q hQ

theorem near_card_bound {m j : ℕ} (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) :
    ((nearWords Q (queryDeficit m j)).card : ℝ)≤envelope m j := by
  rw [envelope_eq_new,WeightedGlobalDimensionBounds.deficit_schedule]
  exact WeightedQueryBudget.near_card_bound (m := j*m) Q hQ

theorem envelope_one {m j : ℕ} (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) : 1≤envelope m j := by
  rw [envelope_eq_new]
  exact WeightedQueryBudget.envelope_one Q hQ

theorem prepared_rows_bound {m j : ℕ} (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) :
    (LightWeightedPreparedWanted.rows Q (bankCut m j) : ℝ)≤envelope m j := by
  rw [envelope_eq_new,WeightedGlobalDimensionBounds.cut_schedule]
  exact WeightedQueryBudget.prepared_rows_bound Q hQ

theorem actual_query_time_bound {m j L : ℕ} (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) :
    (LightWeightedFrozenQuery.queryTime L (bankCut m j) (fixedLength (j*m)) Q : ℝ)≤
      10000*((fixedLength (j*m) : ℝ)+L+1)*((fixedLength (j*m) : ℝ)+1)*envelope m j := by
  rw [envelope_eq_new,WeightedGlobalDimensionBounds.cut_schedule]
  exact WeightedQueryBudget.actual_query_time_bound Q hQ

def width (N : ℕ) (f g : Config) : ℕ :=
  N+f.L+g.L+Nat.log 2 (f.V+1)+Nat.log 2 (g.V+1)+3

theorem actual_prepared_time_bound {m j : ℕ} (f g : Config)
    (hT : f.T=bankCut m j) (Q : TritWord (fixedLength (j*m))) (hQ : HasType Q (fixedPi (j*m))) :
    (LightWeightedPreparedWanted.time f g Q : ℝ)≤
      100000*(width (fixedLength (j*m)) f g : ℝ)^3*envelope m j := by
  rw [envelope_eq_new]
  exact WeightedPreparedBudget.actual_prepared_time_bound f g
    (hT.trans (WeightedGlobalDimensionBounds.cut_schedule m j)) Q hQ

theorem envelope_ge_one (m j : ℕ) : 1≤envelope m j := by
  have hz := gibbs_parameters.2.2.1
  have hq : 0≤queryEntropy := analytic_admissibility.2.1.le
  have hE : 1≤Real.exp ((fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) log_two_pos.le) hq)
  have hp : z^3413539902549447179746663≤1 := pow_le_one₀ hz.le gibbs_parameters.2.2.2.le
  unfold envelope
  exact (one_le_div (pow_pos hz _)).mpr (hp.trans hE)

/-- This prices the actual full inverse-query envelope, not just near leaves. -/
theorem actual_query_envelope_volume {K m n j : ℕ} (hK : 0<K) (hm : 0<m) (hn : 1<n)
    (hj : j≤radixLength m n) :
    (n : ℝ)*((nativePrime K m : ℝ)/partitionCap m)^j*(inflation K m : ℝ)^(4*j)*envelope m j≤
      (Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*(n : ℝ)^WeightedGlobalOversizeRates.queryCharge K m := by
  have hM : 1<outputSize m := by have := outputSize_ge_sixteen hm; omega
  have hp : 0<(nativePrime K m : ℝ) := by exact_mod_cast (nativePrime_prime K m).pos
  have hR : 0<(partitionCap m : ℝ) := by unfold partitionCap; positivity
  have hS : 0<(inflation K m : ℝ) := by exact_mod_cast inflation_pos hK m
  have hnR : 0<(n : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hn
  have hz := gibbs_parameters.2.2.1
  have hratio := div_pos hp hR
  have he : (fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy=
      (j : ℝ)*((fixedLength m : ℝ)*Real.log 2*queryEntropy) := by unfold fixedLength; push_cast; ring
  have hX : 0≤((nativePrime K m : ℝ)/partitionCap m)^j*(inflation K m : ℝ)^(4*j)*
      Real.exp ((fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy) := by positivity
  have hlog : Real.log (((nativePrime K m : ℝ)/partitionCap m)^j*(inflation K m : ℝ)^(4*j)*
      Real.exp ((fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy))≤
      (j : ℝ)*WeightedGlobalOversizeDimensions.querySlope K m := by
    rw [Real.log_mul (mul_pos (pow_pos hratio _) (pow_pos hS _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (pow_pos hratio _).ne' (pow_pos hS _).ne',Real.log_pow,Real.log_pow,
      Real.log_exp,Real.log_div hp.ne' hR.ne',he]
    unfold WeightedGlobalOversizeDimensions.querySlope
    push_cast
    nlinarith
  have hb := prefix_dimension_bound hM hn hj (query_slope_nonneg hK hm) hX hlog
  calc
    _=((n : ℝ)/z^3413539902549447179746663)*(((nativePrime K m : ℝ)/partitionCap m)^j*(inflation K m : ℝ)^(4*j)*
      Real.exp ((fixedLength (j*m) : ℝ)*Real.log 2*queryEntropy)) := by unfold envelope; ring
    _≤((n : ℝ)/z^3413539902549447179746663)*(Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)*
      (n : ℝ)^(2*WeightedGlobalOversizeDimensions.querySlope K m/Real.log (outputSize m : ℝ))) :=
      mul_le_mul_of_nonneg_left hb (div_pos hnR (pow_pos hz 3413539902549447179746663)).le
    _=_ := by rw [←WeightedGlobalOversizeDimensions.query_charge_eq hm,Real.rpow_add hnR,Real.rpow_one]; ring

theorem nat_sup_cast_le {α : Type*} (s : Finset α) (f : α→ℕ) (C : ℝ)
    (hC : 0≤C) (h : ∀ a∈s, (f a : ℝ)≤C) : ((s.sup f : ℕ) : ℝ)≤C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sup_insert,Nat.cast_max]
    exact max_le (h a (Finset.mem_insert_self _ _))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- Maximum of the actual natural prepared-query time functions. This is an
analysis bound; the machine never reads or computes this maximum. -/
def queryMax (m j : ℕ) (f g : Config) : ℕ :=
  (TernaryCoverLocal.vertices (fixedLength (j*m)) (fixedPi (j*m))).sup
    (fun Q => LightWeightedPreparedWanted.time f g Q)

theorem query_time_le_max {m j : ℕ} (f g : Config) (Q : TritWord (fixedLength (j*m)))
    (hQ : HasType Q (fixedPi (j*m))) : LightWeightedPreparedWanted.time f g Q≤queryMax m j f g := by
  apply Finset.le_sup
  simpa [TernaryCoverLocal.vertices] using hQ

theorem query_max_bound {m j : ℕ} (f g : Config) (hT : f.T=bankCut m j) :
    (queryMax m j f g : ℝ)≤100000*(width (fixedLength (j*m)) f g : ℝ)^3*envelope m j := by
  apply nat_sup_cast_le
  · exact mul_nonneg (by positivity) (envelope_pos m j).le
  · intro Q hQ
    exact actual_prepared_time_bound f g hT Q (by simpa [TernaryCoverLocal.vertices] using hQ)


theorem one_le_mul_real {a b : ℝ} (ha : 1≤a) (hb : 1≤b) : 1≤a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Direct bound for the actual frontend natural time, before substituting
native-family dimensions. The added 1000 pays ordinary loop/call overhead. -/
theorem frontend_shape_bound {m j groups count : ℕ} (f g : Config) (hT : f.T=bankCut m j)
    (D X : ℝ) (hD : 1≤D) (hX : 1≤X) (hgroups : (groups : ℝ)≤D) (hcount : (count : ℝ)≤X*D) :
    (LightWeightedCountFrontend.time groups (fixedLength (j*m)) f.L (bankSize m j) count (queryMax m j f g)+1000 : ℕ)≤
      1000000*(width (fixedLength (j*m)) f g : ℝ)^3*D*((bankSize m j : ℝ)+X*envelope m j) := by
  let N := fixedLength (j*m)
  let W := (width N f g : ℝ)
  let B := (bankSize m j : ℝ)
  let E := envelope m j
  have hW : 1≤W := by
    have hn : 1≤width N f g := by unfold width; omega
    dsimp [W]
    exact_mod_cast hn
  have hW3 : 1≤W^3 := one_le_pow₀ hW
  have hB : 1≤B := by
    have hn : 1≤bankSize m j := bank_pos N (bankCut m j)
    dsimp [B]
    exact_mod_cast hn
  have hE : 1≤E := envelope_ge_one m j
  have hD0 : 0≤D := by linarith
  have hX0 : 0≤X := by linarith
  have hE0 : 0≤E := by linarith
  have hB0 : 0≤B := by linarith
  have hW0 : 0≤W^3 := by positivity
  have hbase : ((N : ℝ)+1)*((N : ℝ)+f.L+1)≤W^3 := by
    have hN : (N : ℝ)+1≤W := by dsimp [W,width]; push_cast; linarith
    have hL : (N : ℝ)+f.L+1≤W := by dsimp [W,width]; push_cast; linarith
    calc
      _≤W*W := mul_le_mul hN hL (by positivity) (by linarith)
      _=W^2 := by ring
      _≤W^3 := pow_le_pow_right₀ hW (by decide)
  have hgplus : (groups : ℝ)+1≤2*D := by linarith
  have hbplus : B+1≤2*B := by linarith
  have hxd : 1≤X*D := one_le_mul_real hX hD
  have hcplus : (count : ℝ)+1≤2*(X*D) := by linarith
  have ht := query_max_bound f g hT
  change (queryMax m j f g : ℝ)≤100000*W^3*E at ht
  have heunit : 1≤W^3*E := one_le_mul_real hW3 hE
  have htplus : (queryMax m j f g : ℝ)+1000≤101000*W^3*E := by nlinarith only [ht,heunit]
  have hbank : 40000*((groups : ℝ)+1)*((N : ℝ)+1)*((N : ℝ)+f.L+1)*(B+1)≤160000*W^3*D*B := by
    have hprod := mul_le_mul hgplus hbplus (by linarith) (by linarith : 0≤2*D)
    have hprod' : ((groups : ℝ)+1)*(B+1)≤4*D*B := by nlinarith only [hprod]
    have hm := mul_le_mul hbase hprod' (by positivity : 0≤((groups : ℝ)+1)*(B+1)) hW0
    nlinarith only [hm]
  have hquery : ((count : ℝ)+1)*((queryMax m j f g : ℝ)+1000)≤202000*W^3*D*(X*E) := by
    have hm := mul_le_mul hcplus htplus (by positivity) (by positivity : 0≤2*(X*D))
    nlinarith only [hm]
  have htimeN := LightWeightedCountFrontend.time_bound groups N f.L (bankSize m j) count (queryMax m j f g)
  have htime : (LightWeightedCountFrontend.time groups N f.L (bankSize m j) count (queryMax m j f g) : ℝ)≤
      40000*((groups : ℝ)+1)*((N : ℝ)+1)*((N : ℝ)+f.L+1)*(B+1)+
        ((count : ℝ)+1)*((queryMax m j f g : ℝ)+1000) := by dsimp [B]; exact_mod_cast htimeN
  have hunit : 1≤W^3*D*B := one_le_mul_real (one_le_mul_real hW3 hD) hB
  have hqnonneg : 0≤W^3*D*(X*E) := by positivity
  change _≤1000000*W^3*D*(B+X*E)
  push_cast
  nlinarith only [htime,hbank,hquery,hunit,hqnonneg]

def principalExponent (K k c d m : ℕ) : ℝ :=
  max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)+overheadCharge k c d m

def dimensionConstant (K k c d m : ℕ) : ℝ :=
  1000000*(baseFactor K k c d m : ℝ)*
    (Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)

theorem dimensionConstant_nonneg (K k c d m : ℕ) : 0≤dimensionConstant K k c d m := by
  have hz := gibbs_parameters.2.2.1
  unfold dimensionConstant
  positivity

/-- The literal repeated family/carry/raw-cap factor is inserted into the
actual frontend natural time. This includes the larger field's p/Rbar volume. -/
theorem physical_prefix_bound {K k m n j groups count b : ℕ}
    (hK : 0<K) (hk : 0<k) (hm : 0<m) (hn : 1<n) (hj : j≤radixLength m n)
    (c d : ℕ) (hb : b≤c*(fixedLength m+1)^d)
    (f g : Config) (hT : f.T=bankCut m j)
    (hgroups : groups≤(b*(nativeFamily K m k).length*
      WeightedGlobalCoverCapParameters.rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) k)^j)
    (hcount : (count : ℝ)≤(n : ℝ)*((nativePrime K m : ℝ)/partitionCap m)^j*
      ((b*(nativeFamily K m k).length*
        WeightedGlobalCoverCapParameters.rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) k : ℕ) : ℝ)^j) :
    (LightWeightedCountFrontend.time groups (fixedLength (j*m)) f.L (bankSize m j) count (queryMax m j f g)+1000 : ℕ)≤
      dimensionConstant K k c d m*(width (fixedLength (j*m)) f g : ℝ)^3*
        (n : ℝ)^principalExponent K k c d m := by
  let S := (inflation K m : ℝ)^(4*j)
  let B := (baseFactor K k c d m : ℝ)^j
  let X := (n : ℝ)*((nativePrime K m : ℝ)/partitionCap m)^j
  have hs : (1 : ℝ)≤ inflation K m := by exact_mod_cast inflation_pos hK m
  have hbpos : (1 : ℝ)≤baseFactor K k c d m := by exact_mod_cast baseFactor_pos K k c d m
  have hS : 1≤S := one_le_pow₀ hs
  have hB : 1≤B := one_le_pow₀ hbpos
  have hR : 0<(partitionCap m : ℝ) := by unfold partitionCap; positivity
  have hpR : (partitionCap m : ℝ)≤nativePrime K m := by exact_mod_cast partition_le_native hK m
  have hratio : 1≤(nativePrime K m : ℝ)/partitionCap m := (one_le_div hR).mpr hpR
  have hX : 1≤X := one_le_mul_real (by exact_mod_cast hn.le) (one_le_pow₀ hratio)
  have hfacN := repeated_native_family_factor_bound K k c d m b j hb
  have hfac : (((b*(nativeFamily K m k).length*
      WeightedGlobalCoverCapParameters.rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) k : ℕ) : ℝ)^j)≤S*B := by
    dsimp [S,B]
    exact_mod_cast hfacN
  have hgR : (groups : ℝ)≤S*B := (by exact_mod_cast hgroups : (groups : ℝ)≤_).trans hfac
  have hcR : (count : ℝ)≤X*(S*B) := hcount.trans (mul_le_mul_of_nonneg_left hfac (show 0≤X from by linarith))
  have ht := frontend_shape_bound f g hT (S*B) X (one_le_mul_real hS hB) hX hgR hcR
  have hbVol := WeightedGlobalOversizeDimensions.actual_bank_volume hK hm hn hj
  have hqVol := actual_query_envelope_volume hK hm hn hj
  have hvol : S*((bankSize m j : ℝ)+X*envelope m j)≤
      (Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*
        (n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m) := by
    have hnr : (1 : ℝ)≤n := by exact_mod_cast hn.le
    have h1 := Real.rpow_le_rpow_of_exponent_le hnr (le_max_left (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m))
    have h2 := Real.rpow_le_rpow_of_exponent_le hnr (le_max_right (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m))
    have hB' := hbVol.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    have hQ' := hqVol.trans (mul_le_mul_of_nonneg_left h2 (div_pos (Real.exp_pos _) (pow_pos gibbs_parameters.2.2.1 3413539902549447179746663)).le)
    dsimp [S,X] at *
    nlinarith only [hB',hQ']
  have hbase := base_factor_prefix_bound hK hk hm hn hj c d
  change B≤(baseFactor K k c d m : ℝ)*(n : ℝ)^overheadCharge k c d m at hbase
  have hmain := mul_le_mul_of_nonneg_left hvol (by positivity : 0≤1000000*(width (fixedLength (j*m)) f g : ℝ)^3*B)
  have hbase' := mul_le_mul_of_nonneg_right hbase
    (by have hz := gibbs_parameters.2.2.1; positivity : 0≤1000000*(width (fixedLength (j*m)) f g : ℝ)^3*
      (Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*
      (n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m))
  have hnR : 0<(n : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hn
  have heq : (n : ℝ)^overheadCharge k c d m*(n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)=
      (n : ℝ)^principalExponent K k c d m := by rw [←Real.rpow_add hnR]; congr 1; unfold principalExponent; ring
  calc
    _≤1000000*(width (fixedLength (j*m)) f g : ℝ)^3*(S*B)*
      ((bankSize m j : ℝ)+X*envelope m j) := ht
    _=1000000*(width (fixedLength (j*m)) f g : ℝ)^3*B*
      (S*((bankSize m j : ℝ)+X*envelope m j)) := by ring
    _≤1000000*(width (fixedLength (j*m)) f g : ℝ)^3*B*
      ((Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*
        (n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)) := hmain
    _=B*(1000000*(width (fixedLength (j*m)) f g : ℝ)^3*
      (Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*
        (n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)) := by ring
    _≤_ := hbase'
    _=dimensionConstant K k c d m*(width (fixedLength (j*m)) f g : ℝ)^3*
      (n : ℝ)^principalExponent K k c d m := by
      unfold dimensionConstant
      rw [show (baseFactor K k c d m : ℝ)*(n : ℝ)^overheadCharge k c d m*
        (1000000*(width (fixedLength (j*m)) f g : ℝ)^3*
          (Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*
          (n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m))=
        (1000000*(baseFactor K k c d m : ℝ)*
          (Real.exp (WeightedGlobalOversizeDimensions.bankSlope K m)+Real.exp (WeightedGlobalOversizeDimensions.querySlope K m)/z^3413539902549447179746663)*
          (width (fixedLength (j*m)) f g : ℝ)^3)*
          ((n : ℝ)^overheadCharge k c d m*(n : ℝ)^max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)) by ring,
        heq]



def prefixTime (m n j : ℕ) (f g : Config) (groups count : ℕ) : ℕ :=
  LightWeightedCountFrontend.time groups (fixedLength (j*m)) f.L (bankSize m j) count (queryMax m j f g)+1000

def allPrefixTime (m : ℕ) (f g : ℕ→ℕ→Config) (groups wanted : ℕ→ℕ→ℕ)
    (channels : ℕ→ℕ) (n : ℕ) : ℕ :=
  channels n*∑ j ∈ Finset.range (radixLength m n+1), prefixTime m n j (f n j) (g n j) (groups n j) (wanted n j)

/-- Word-value logarithms may depend on the original input size, so they are
bounded by the full radix length, uniformly over every prefix. -/
theorem width_bound_from_logs {m n j v : ℕ} (hj : j≤radixLength m n) (f g : Config)
    (hf : f.L≤2*fixedLength (j*m)) (hg : g.L≤2*fixedLength (j*m))
    (hv : Nat.log 2 (f.V+1)+Nat.log 2 (g.V+1)≤v*(radixLength m n+1)) :
    width (fixedLength (j*m)) f g≤(5*fixedLength m+v+3)*(radixLength m n+1) := by
  have hlen : fixedLength (j*m)=j*fixedLength m := by unfold fixedLength; ring
  have hN := Nat.mul_le_mul_right (fixedLength m) hj
  unfold width
  rw [hlen] at hf hg ⊢
  nlinarith only [hf,hg,hv,hN]

/-- Actual time summed over every prefix and every fixed or polynomially many
moment channels. All hypotheses are literal cardinality or word-log bounds. -/
theorem all_prefix_time_bound {K k m b C A degree : ℕ}
    (hK : 0<K) (hk : 0<k) (hm : 0<m) (c d : ℕ) (hb : b≤c*(fixedLength m+1)^d)
    (f g : ℕ→ℕ→Config) (groups wanted : ℕ→ℕ→ℕ) (channels : ℕ→ℕ)
    (hT : ∀ n, 1<n → ∀ j≤radixLength m n, (f n j).T=bankCut m j)
    (hgroups : ∀ n, 1<n → ∀ j≤radixLength m n, groups n j≤
      (b*(nativeFamily K m k).length*rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) k)^j)
    (hwanted : ∀ n, 1<n → ∀ j≤radixLength m n, (wanted n j : ℝ)≤
      (n : ℝ)*((nativePrime K m : ℝ)/partitionCap m)^j*
        ((b*(nativeFamily K m k).length*rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) k : ℕ) : ℝ)^j)
    (hwidth : ∀ n, 1<n → ∀ j≤radixLength m n,
      width (fixedLength (j*m)) (f n j) (g n j)≤C*(radixLength m n+1))
    (hchannels : ∀ n, 1<n → channels n≤A*(radixLength m n+1)^degree)
    (n : ℕ) (hn : 1<n) :
    (allPrefixTime m f g groups wanted channels n : ℝ)≤
      ((A : ℝ)*dimensionConstant K k c d m*(C : ℝ)^3)*((radixLength m n : ℝ)+1)^(degree+4)*
        (n : ℝ)^principalExponent K k c d m := by
  let R := ((radixLength m n : ℝ)+1)
  let E := (n : ℝ)^principalExponent K k c d m
  let D := dimensionConstant K k c d m
  have hD : 0≤D := dimensionConstant_nonneg K k c d m
  have hR : 0≤R := by dsimp [R]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hp : ∀ j∈Finset.range (radixLength m n+1),
      (prefixTime m n j (f n j) (g n j) (groups n j) (wanted n j) : ℝ)≤D*(C : ℝ)^3*R^3*E := by
    intro j hj
    have hj' : j≤radixLength m n := by have := Finset.mem_range.mp hj; omega
    have h := physical_prefix_bound hK hk hm hn hj' c d hb (f n j) (g n j)
      (hT n hn j hj') (hgroups n hn j hj') (hwanted n hn j hj')
    have hw : (width (fixedLength (j*m)) (f n j) (g n j) : ℝ)≤(C : ℝ)*R := by
      dsimp [R]
      exact_mod_cast hwidth n hn j hj'
    have hw3 := pow_le_pow_left₀ (by positivity : (0 : ℝ)≤width (fixedLength (j*m)) (f n j) (g n j)) hw 3
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw3 hD) hE
    change _≤D*(C : ℝ)^3*R^3*E
    dsimp [D,E] at hmul
    exact h.trans (by simpa only [mul_pow,mul_assoc] using hmul)
  have hsum : ((∑ j ∈ Finset.range (radixLength m n+1),
      prefixTime m n j (f n j) (g n j) (groups n j) (wanted n j) : ℕ) : ℝ)≤D*(C : ℝ)^3*R^4*E := by
    rw [Nat.cast_sum]
    have h := Finset.sum_le_sum hp
    have he : (∑ _j ∈ Finset.range (radixLength m n+1), D*(C : ℝ)^3*R^3*E)=D*(C : ℝ)^3*R^4*E := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp [R]
      push_cast
      ring
    exact h.trans_eq he
  have hchan : (channels n : ℝ)≤(A : ℝ)*R^degree := by dsimp [R]; exact_mod_cast hchannels n hn
  have htotal := mul_le_mul hchan hsum (by positivity : (0 : ℝ)≤
    ((∑ j ∈ Finset.range (radixLength m n+1), prefixTime m n j (f n j) (g n j) (groups n j) (wanted n j) : ℕ) : ℝ))
      (by positivity : (0 : ℝ)≤(A : ℝ)*R^degree)
  unfold allPrefixTime
  rw [Nat.cast_mul]
  change _≤((A : ℝ)*D*(C : ℝ)^3)*R^(degree+4)*E
  exact htotal.trans_eq (by rw [pow_add]; ring)

def frontendExponent : ℝ :=1920279408184742288378697551909589120/1000000000000000000000000000000000000

theorem frontend_margin : targetExponent-frontendExponent=(11621302448090410880/1000000000000000000000000000000000000 : ℝ) := by
  norm_num [targetExponent,frontendExponent]

theorem principal_exponent_lt {K m : ℕ} (hK : 10000000000000000000000000000000000000≤K) (c d : ℕ)
    (hgood : GoodBlock K m)
    (hover : overheadCharge (selectedMoment K) c d m<microAllowance K) :
    principalExponent K (selectedMoment K) c d m<frontendExponent := by
  have hmax : max (WeightedGlobalOversizeRates.bankCharge K m) (WeightedGlobalOversizeRates.queryCharge K m)<softCertificate :=
    max_lt hgood.2.1 hgood.2.2.1
  have hkr : (10000000000000000000000000000000000000 : ℝ)≤K := by exact_mod_cast hK
  have hkp : (0 : ℝ)<K := by linarith
  have hmicro : microAllowance K<(1/500000000000000000000000000000000000 : ℝ) := by
    unfold microAllowance
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hsum := add_lt_add hmax hover
  have hbound : softCertificate+microAllowance K<frontendExponent := by
    norm_num [softCertificate,frontendExponent]
    linarith
  exact hsum.trans hbound

/-- Uniform, genuine all-prefix natural time bound for the physical frontend,
including polynomial channel overhead, strictly below the requested 1.921. -/
theorem all_prefix_eventually {K m b C A degree : ℕ}
    (hK : 10000000000000000000000000000000000000≤K) (c d : ℕ) (hb : b≤c*(fixedLength m+1)^d)
    (hgood : GoodBlock K m)
    (hover : overheadCharge (selectedMoment K) c d m<microAllowance K)
    (f g : ℕ→ℕ→Config) (groups wanted : ℕ→ℕ→ℕ) (channels : ℕ→ℕ)
    (hT : ∀ n, 1<n → ∀ j≤radixLength m n, (f n j).T=bankCut m j)
    (hgroups : ∀ n, 1<n → ∀ j≤radixLength m n, groups n j≤
      (b*(nativeFamily K m (selectedMoment K)).length*
        rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) (selectedMoment K))^j)
    (hwanted : ∀ n, 1<n → ∀ j≤radixLength m n, (wanted n j : ℝ)≤
      (n : ℝ)*((nativePrime K m : ℝ)/partitionCap m)^j*
        ((b*(nativeFamily K m (selectedMoment K)).length*
          rawThreshold (nativePrime K m) (sourceCap m (nativePrime K m)) (selectedMoment K) : ℕ) : ℝ)^j)
    (hwidth : ∀ n, 1<n → ∀ j≤radixLength m n,
      width (fixedLength (j*m)) (f n j) (g n j)≤C*(radixLength m n+1))
    (hchannels : ∀ n, 1<n → channels n≤A*(radixLength m n+1)^degree) :
    ∀ᶠ n : ℕ in atTop, (allPrefixTime m f g groups wanted channels n : ℝ)≤(n : ℝ)^frontendExponent := by
  have hk : 0<K := by omega
  have hdim := dimensionConstant_nonneg K (selectedMoment K) c d m
  have hA : 0≤(A : ℝ)*dimensionConstant K (selectedMoment K) c d m*(C : ℝ)^3 := by positivity
  have he := principal_exponent_lt hK c d hgood hover
  have habsorb := WeightedGlobalRadixOverhead.polynomial_dimension_budget hgood.1
    ((A : ℝ)*dimensionConstant K (selectedMoment K) c d m*(C : ℝ)^3) 1
    (principalExponent K (selectedMoment K) c d m) frontendExponent hA (by norm_num) he (degree+4)
    (fun n => (n : ℝ)^principalExponent K (selectedMoment K) c d m) (by intro n hn; simp)
  filter_upwards [habsorb,eventually_gt_atTop (1 : ℕ)] with n hn hn'
  exact (all_prefix_time_bound hk (selectedMoment_pos hk) hgood.1 c d hb f g groups wanted channels
    hT hgroups hwanted hwidth hchannels n hn').trans hn

/-- The same fixed block satisfies the actual cardinality rates and the
small repeated-family overhead required above. -/
theorem exists_fixed_block {K : ℕ} (hK : 10000000000000000000000000000000000000≤K) (c d minimum : ℕ) :
    ∃ m, minimum≤m ∧ GoodBlock K m ∧
      overheadCharge (selectedMoment K) c d m<microAllowance K ∧
      principalExponent K (selectedMoment K) c d m<frontendExponent := by
  obtain ⟨m,hm,hgood,hover⟩ := common_fixed_block hK c d minimum
  exact ⟨m,hm,hgood,hover,principal_exponent_lt hK c d hgood hover⟩


/-- Group dispatch changes only source-bank pointers; it leaves the actual
prepared-query running-time function unchanged. -/
@[simp] theorem prepared_time_sourceConfig {N : ℕ} (f g : Config) (Q : TritWord N)
    (fbase gbase stride tail group : ℕ) :
    LightWeightedPreparedWanted.time
      (LightWeightedWantedRowDispatch.sourceConfig f fbase stride tail group)
      (LightWeightedWantedRowDispatch.sourceConfig g gbase stride tail group) Q=
      LightWeightedPreparedWanted.time f g Q := rfl

/-- Directly discharges CountFrontend.meets' per-literal-row time premise. -/
theorem literal_query_time_le_max {m j : ℕ} (f g : Config)
    (Q : TritWord (fixedLength (j*m))) (hQ : HasType Q (fixedPi (j*m)))
    (fbase gbase stride tail group : ℕ) :
    LightWeightedPreparedWanted.time
      (LightWeightedWantedRowDispatch.sourceConfig f fbase stride tail group)
      (LightWeightedWantedRowDispatch.sourceConfig g gbase stride tail group) Q≤queryMax m j f g := by
  simpa only [prepared_time_sourceConfig] using query_time_le_max f g Q hQ

end ThreeSum.WeightedGlobalCountFrontendBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


