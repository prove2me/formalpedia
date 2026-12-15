-- Prove2me | Definitions.hex_58.hex_85.Def_NCTBatch202
-- name    : NCTBatch202
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:44:22.768584+00:00
-- url     : https://prove2.me/theorems/58852640-479b-5740-9ce0-098ba13ab327
-- title:
--   Prefix conditioning and the auxiliary sampling program
-- statement:
--   The conditional distribution of a question given its prefix determines the next readout. The programs scan the auxiliary registers and sample the required data within the stated bounds.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AuxiliaryScanProgram.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.PauliErrorParameters, MIPRE.Foundations.Introspection.AuxiliaryPrefixSolve, MIPRE.Foundations.Introspection.SourceCompilerCost, MIPRE.Foundations.Introspection.PrefixLaw, MIPRE.Foundations.Introspection.ConditionalNormalizerStep.

import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_17.hex_60.Def_NCTBatch032
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_9f.hex_d9.Def_NCTBatch107
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_c0.hex_92.Def_NCTBatch174
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_dc.hex_30.Def_NCTBatch191
import Definitions.hex_fc.hex_da.Def_NCTBatch121

/- MIPRE.Foundations.Introspection.PauliErrorParameters -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Canonical parameters absorb the actual QLD error tails

At degree one, the QLD loss is `a*m^a*(ε^b+q^(-b)+2^(-b*m))`.
The field size and dyadic point dimension chosen by the executable sampler make
both residual terms polynomially small in `λ*n`, with uniform constants.
-/

noncomputable section
namespace MIPRE.Introspection.PauliErrorParameters
open SourceCompiler PauliSamplerParameters

/-- The degree-one specialization of the external QLD error profile. -/
def qldError (a b m q ε : ℝ) : ℝ :=
  a * m ^ a * (ε ^ b + q ^ (-b) + (2 : ℝ) ^ (-b * m))

/-- A coefficient covering the dimension factor and both residual tails. -/
def profileCoefficient (a c : ℝ) : ℝ := max 1 (max a (2 * a * (c + 1) ^ a))

theorem profileCoefficient_one_le (a c : ℝ) : 1 ≤ profileCoefficient a c := le_max_left _ _

/-- The two QLD tails are absorbed from elementary lower bounds on `q` and
`2^(2m)`. These bounds are discharged for the executable parameters below. -/
theorem qldError_le_profile {a b c x m q ε : ℝ}
    (ha : 1 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1) (hc : 1 ≤ c)
    (hcb : 2 * a + 2 ≤ c * b) (hx : 1 ≤ x) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hmx : m ≤ (c + 1) * x) (hqx : x ^ c ≤ q)
    (h2x : x ^ c ≤ (2 : ℝ) ^ (2 * m)) :
    qldError a b m q ε ≤ errorProfile (profileCoefficient a c) b x ε := by
  have ha0 : 0 ≤ a := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hcp : 0 ≤ c + 1 := by linarith
  have hxcp := Real.rpow_pos_of_pos hxp c
  have hq := Real.rpow_le_rpow_of_nonpos hxcp hqx (show -b ≤ 0 by linarith)
  rw [← Real.rpow_mul hx0] at hq
  have h2 := Real.rpow_le_rpow_of_nonpos hxcp h2x (show -b / 2 ≤ 0 by linarith)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hx0] at h2
  have hexp : 2 * m * (-b / 2) = -b * m := by ring
  rw [hexp] at h2
  have hmPow := Real.rpow_le_rpow hm hmx ha0
  rw [Real.mul_rpow hcp hx0] at hmPow
  have hqTail : x ^ a * q ^ (-b) ≤ x ^ (-b) := by
    calc
      _ ≤ x ^ a * x ^ (c * -b) := mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hx0 _)
      _ = x ^ (a + c * -b) := (Real.rpow_add hxp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
  have h2Tail : x ^ a * (2 : ℝ) ^ (-b * m) ≤ x ^ (-b) := by
    calc
      _ ≤ x ^ a * x ^ (c * (-b / 2)) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0 _)
      _ = x ^ (a + c * (-b / 2)) := (Real.rpow_add hxp _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
  let K := a * (c + 1) ^ a
  have hK : 0 ≤ K := mul_nonneg ha0 (Real.rpow_nonneg hcp _)
  have hq0 : 0 ≤ q := hxcp.le.trans hqx
  have hrest : 0 ≤ ε ^ b + q ^ (-b) + (2 : ℝ) ^ (-b * m) := by positivity
  have hmain : qldError a b m q ε ≤ K * (x ^ a * ε ^ b + 2 * x ^ (-b)) := by
    calc
      _ ≤ a * ((c + 1) ^ a * x ^ a) *
          (ε ^ b + q ^ (-b) + (2 : ℝ) ^ (-b * m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmPow ha0) hrest
      _ = K * (x ^ a * ε ^ b + x ^ a * q ^ (-b) + x ^ a * (2 : ℝ) ^ (-b * m)) := by
        dsimp [K]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  have haA : a ≤ profileCoefficient a c := (le_max_left _ _).trans (le_max_right _ _)
  have hKA : 2 * K ≤ profileCoefficient a c := by
    simpa only [K, profileCoefficient, mul_assoc] using
      ((le_max_right a (2 * a * (c + 1) ^ a)).trans (le_max_right 1 _))
  have hK1 : K ≤ profileCoefficient a c := by linarith
  have hxPow := Real.rpow_le_rpow_of_exponent_le hx haA
  have hεpow := Real.rpow_nonneg hε b
  have hxNeg := Real.rpow_nonneg hx0 (-b)
  have hfirst := mul_le_mul_of_nonneg_right hxPow hεpow
  have hf := mul_le_mul hK1 hfirst (mul_nonneg (Real.rpow_nonneg hx0 _) hεpow)
    (by linarith [profileCoefficient_one_le a c])
  have ht := mul_le_mul_of_nonneg_right hKA hxNeg
  unfold errorProfile
  nlinarith

/-- The executable field has at least `(λ*n)^c` elements. -/
theorem canonical_field_lower (c lam n : ℕ) (hx : 2 ≤ lam * n) :
    (lam * n) ^ c ≤ 2 ^ fieldBits c lam n := by
  have ht : canonicalLog lam n = lam * n := Nat.max_eq_right hx
  have hs : lam * n ≤ 2 ^ (lam * n - 1).size := by
    have := Nat.lt_size_self (lam * n - 1)
    omega
  unfold fieldBits
  rw [ht]
  calc
    (lam * n) ^ c ≤ (2 ^ (lam * n - 1).size) ^ c := Nat.pow_le_pow_left hs c
    _ = 2 ^ ((lam * n - 1).size * c) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- The lower dyadic rounding of `c*λ*n+1` loses at most a factor of two. -/
theorem canonical_register_lower (c lam n : ℕ) (hx : 2 ≤ lam * n) :
    c * (lam * n) ≤ 2 * registerPower c lam n := by
  have ht : canonicalLog lam n = lam * n := Nat.max_eq_right hx
  have hs := Nat.size_pos.mpr (show 0 < c * canonicalLog lam n + 1 by omega)
  have hp := Nat.lt_size_self (c * canonicalLog lam n + 1)
  have he : (c * canonicalLog lam n + 1).size =
      ((c * canonicalLog lam n + 1).size - 1) + 1 := by omega
  rw [he, pow_succ] at hp
  change c * canonicalLog lam n + 1 < registerPower c lam n * 2 at hp
  rw [ht] at hp
  omega

/-- The actual `2^(-b*m)` tail is controlled by taking half the power of this
inequality; the exponent is not replaced by `2^(-2*b*m)`. -/
theorem canonical_exponential_lower (c lam n : ℕ) (hx : 2 ≤ lam * n) :
    (lam * n) ^ c ≤ 2 ^ (2 * registerPower c lam n) := by
  calc
    (lam * n) ^ c ≤ (2 ^ (lam * n)) ^ c :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) c
    _ = 2 ^ ((lam * n) * c) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (by simpa only [Nat.mul_comm] using canonical_register_lower c lam n hx)

/-- The canonical point dimension has a fixed linear bound. -/
theorem canonical_register_upper (c lam n : ℕ) (hx : 2 ≤ lam * n) :
    registerPower c lam n ≤ (c + 1) * (lam * n) := by
  have ht : canonicalLog lam n = lam * n := Nat.max_eq_right hx
  have hm := registerPower_le c lam n
  rw [ht] at hm
  nlinarith

/-- The QLD profile for the parameters computed by the sampler has the
uniform introspection shape, including both residual terms. -/
theorem canonical_qldError_le_profile {a b : ℝ} (ha : 1 ≤ a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (c : ℕ) (hc : 2 ≤ c)
    (hcb : 2 * a + 2 ≤ (c : ℝ) * b) (lam n : ℕ) (hx : 2 ≤ lam * n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    qldError a b (registerPower c lam n) (2 ^ fieldBits c lam n : ℕ) ε ≤
      errorProfile (profileCoefficient a c) b (lam * n) ε := by
  apply qldError_le_profile ha hb0 hb1 (by exact_mod_cast (show 1 ≤ c by omega)) hcb
    (by exact_mod_cast (show 1 ≤ lam * n by omega)) (Nat.cast_nonneg _) hε
  · exact_mod_cast canonical_register_upper c lam n hx
  · rw [Real.rpow_natCast]
    exact_mod_cast canonical_field_lower c lam n hx
  · rw [Real.rpow_natCast,
      show (2 : ℝ) * (registerPower c lam n : ℝ) = ((2 * registerPower c lam n : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_natCast]
    exact_mod_cast canonical_exponential_lower c lam n hx

/-- The executable sampler can use one even constant meeting the required
tail exponent, independently of the verifier and its index. -/
theorem exists_even_constant (a : ℝ) {b : ℝ} (hb0 : 0 < b) :
    ∃ c : ℕ, 2 ≤ c ∧ Even c ∧ 2 * a + 2 ≤ (c : ℝ) * b := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((a + 1) / b))
  have hN1 : 1 ≤ N := by exact_mod_cast ((le_max_left _ _).trans hN)
  have hNb : a + 1 ≤ (N : ℝ) * b :=
    (div_le_iff₀ hb0).mp ((le_max_right _ _).trans hN)
  refine ⟨2 * N, by omega, ⟨N, by omega⟩, ?_⟩
  push_cast
  nlinarith

end MIPRE.Introspection.PauliErrorParameters
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryPrefixSolve -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Witness-preserving attainable-prefix extension

A source sampler only promises correct linear and factor queries on attained
prefixes. The next witness is obtained by binary Gaussian elimination and
replacing only the fresh register in the preceding witness. This preserves
all earlier outputs and avoids enumerating the exponentially larger seed set.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryPrefix
open Finset CLChecks

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem mapOfPrefix_outputPrefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    P.mapOfPrefix k (P.outputPrefix k y) = P.mapOfPrefix k y := by
  induction P generalizing T k y with
  | zero => simp
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨ha, hb⟩ := proj_outputPrefix_cons hP k y
      simp only [CL.CLFun.mapOfPrefix_cons_succ]
      rw [ha, hb, ih _ (hP.2 _) k _]

theorem outputPrefix_step {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    P.outputPrefix (k + 1) y = P.outputPrefix k y + CL.proj (P.factorOfPrefix k y) y := by
  have hd : Disjoint (prefixRegister P k y) (P.factorOfPrefix k y) := by
    apply disjoint_left.mpr
    intro i hi hs
    exact (mem_sdiff.mp (stageFactor_subset_residual hP k y hs)).2 hi
  rw [← proj_prefixRegister hP, prefixRegister_step, CL.proj_union_of_disjoint hd,
    proj_prefixRegister hP]

/-- Retain the old seed outside the fresh register and insert a solved seed there. -/
def replaceSeed (P : CL.CLFun F ι ℓ) (k : ℕ) (u x z : ι → F) : ι → F :=
  CL.proj (P.factorOfPrefix k u)ᶜ x + CL.proj (P.factorOfPrefix k u) z

theorem replaceSeed_old {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (u x z : ι → F)
    (hx : (P.truncate k).eval x = u) :
    (P.truncate k).eval (replaceSeed P k u x z) = u := by
  apply truncate_fibre_of_agree hP k u x _ _ hx
  intro i hi
  have hn : i ∉ P.factorOfPrefix k u := by
    intro hs
    exact (mem_sdiff.mp (stageFactor_subset_residual hP k u hs)).2 hi
  simp [replaceSeed, CL.proj_apply, hn]

theorem replaceSeed_next {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (u x z : ι → F)
    (hx : (P.truncate k).eval x = u) :
    (P.truncate (k + 1)).eval (replaceSeed P k u x z) = u + P.mapOfPrefix k u z := by
  rw [truncate_eval_step hP, replaceSeed_old hP k u x z hx]
  congr 1
  rw [← CL.RegLinear.toLinearMap_apply, stageLinear_toLinearMap]
  rw [← stageLinear_toLinearMap P k u]
  change (stageLinear P k u) (replaceSeed P k u x z) = (stageLinear P k u) z
  simp [replaceSeed, CL.RegLinear.apply_proj_compl]

/-- A consistent stage equation extends a legal prefix using only a linear solve. -/
theorem extend_claimed {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x z : ι → F)
    (hx : (P.truncate k).eval x = P.outputPrefix k y)
    (hz : P.mapOfPrefix k (P.outputPrefix k y) z = CL.proj (P.factorOfPrefix k y) y) :
    (P.truncate (k + 1)).eval (replaceSeed P k (P.outputPrefix k y) x z) =
      P.outputPrefix (k + 1) y := by
  rw [replaceSeed_next hP k _ x z hx, hz, outputPrefix_step hP]

open LowDegree.BinaryLinear Cost

/-- The concrete polynomial-time matrix solver applied to the queried stage matrix. -/
def solveStage {n : ℕ} (L : (Fin n → CL.𝔽₂) →ₗ[CL.𝔽₂] (Fin n → CL.𝔽₂))
    (v : Fin n → CL.𝔽₂) : Fin n → CL.𝔽₂ :=
  vectorValue n (matrixSolveProg (unary n, matrixBits (LinearMap.toMatrix' L), vectorBits v))

theorem solveStage_correct {n : ℕ}
    (L : (Fin n → CL.𝔽₂) →ₗ[CL.𝔽₂] (Fin n → CL.𝔽₂))
    (v : Fin n → CL.𝔽₂) (hv : ∃ x, L x = v) : L (solveStage L v) = v := by
  have he : (LinearMap.toMatrix' L).mulVecLin = L := Matrix.toLin'_toMatrix' L
  have hv' : ∃ x, (LinearMap.toMatrix' L).mulVec x = v := by
    simpa only [← Matrix.mulVecLin_apply, he] using hv
  have h := matrixSolveProg_correct (LinearMap.toMatrix' L) v hv'
  simpa only [← Matrix.mulVecLin_apply, he, solveStage] using h

end MIPRE.Introspection.AuxiliaryPrefix
end

end

/- MIPRE.Foundations.Introspection.SourceCompilerCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Composed execution cost of the actual source component

This accounts for parameter generation, the clocked sampler dimension query,
format checks, source-question unpadding, and the clocked original decider.
The bound applies to all raw inputs and arbitrary source program texts.
-/

noncomputable section

namespace MIPRE.Introspection.SourceCompiler

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program

def callCost (route : PolyTimeFun Data (Bool × Data)) (post : PolyTimeFun (Data × Data) Data)
    (x a ctx : Data) (T : ℕ) : ℕ :=
  route.timeBound.eval x.size + 3*a.size + 3*ctx.size + T+T +
    post.timeBound.eval (ctx.size+T+1) + 18

theorem call_runs_cost (route : PolyTimeFun Data (Bool × Data))
    (post : PolyTimeFun (Data × Data) Data) {p : Prog} (hp : p.WellScoped 1)
    (x a ctx r : Data) (T t : ℕ) (ht : t ≤ T)
    (hroute : route x = (true,.cons a ctx)) (hr : p.Runs a r t) :
    ∃ time ≤ callCost route post x a ctx T,
      (routeOneCall route p post).Runs x (post (ctx,r)) time := by
  obtain ⟨time,hb,hh⟩ := routeOneCall_indirect_cost route hp post x a ctx r t hroute hr
  have hs : r.size ≤ T := hr.size_le.trans ht
  have hm := polynomial_eval_mono post.timeBound (Nat.add_le_add_right (Nat.add_le_add_left hs ctx.size) 1)
  refine ⟨time,hb.trans ?_,hh⟩
  dsimp only [callCost]
  omega

def conditionalCost (route : PolyTimeFun Data (Bool × Data)) (x a : Data) (T : ℕ) : ℕ :=
  callCost route snd x a .nil T + 5

theorem conditional_haltsWithin (route : PolyTimeFun Data (Bool × Data))
    {p : Prog} (hp : p.WellScoped 1) (x a : Data) (T : ℕ)
    (ready : Prop) [Decidable ready]
    (hroute : route x = if ready then (true,.cons a .nil) else (false,encode false))
    (hr : HaltsWithin p a T) :
    HaltsWithin (routeOneCall route p snd) x (conditionalCost route x a T) := by
  by_cases h : ready
  · obtain ⟨r,t,ht,hh⟩ := hr
    obtain ⟨time,hb,hout⟩ := call_runs_cost route snd hp x a .nil r T t ht
      (by rw [hroute,if_pos h]) hh
    exact ⟨r,time,hb.trans (Nat.le_add_right _ _),hout⟩
  · obtain ⟨time,hb,hout⟩ := routeOneCall_direct_cost route p snd x (encode false)
      (by rw [hroute,if_neg h])
    refine ⟨_,time,hb.trans ?_,hout⟩
    change _ + 1 + 4 ≤ _
    dsimp only [conditionalCost,callCost]
    omega

def projectedCost (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) (x : Data) : ℕ :=
  conditionalCost projectedRoute x (projectedCall (readInput x))
    (ClockSimulation.simulationCost k lam U D (projectedCall (readInput x)))

theorem projectedProg_haltsWithin (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) (x : Data) :
    HaltsWithin (projectedProg (ClockSimulation.decider k lam U D).prog) x (projectedCost k lam U D x) :=
  conditional_haltsWithin projectedRoute (ClockSimulation.decider k lam U D).closed x _ _
    (RawReady x) (projectedRoute_apply x) (ClockSimulation.decider_haltsWithin k lam U D _)

def finalCost (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) (x : Data) : ℕ :=
  conditionalCost finalRoute x (encode (finalInput x))
    (projectedCost k lam U D (encode (finalInput x)))

theorem finalStage_haltsWithin (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) (x : Data) :
    HaltsWithin (finalStage k lam U D) x (finalCost k lam U D x) :=
  conditional_haltsWithin finalRoute (projectedProg_closed (ClockSimulation.decider k lam U D).closed)
    x _ _ (Prepared x) (finalRoute_apply x) (projectedProg_haltsWithin k lam U D _)

def rawSimulationCost (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x : Data) : ℕ :=
  ClockSimulation.clockStageCost k lam x +
    ClockSimulation.reindexStageCost S x (ansBound k lam (ClockSimulation.indexReader x)) +
    U.bound.eval (ansBound k lam (ClockSimulation.indexReader x) + esize S +
      (ClockSimulation.reindexed x).size) + 2

theorem rawSimulation_runs_cost (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x : Data) :
    ∃ time ≤ rawSimulationCost k lam U S x, (ClockSimulation.prog k lam U S).Runs x
      (clockedResult S (ClockSimulation.reindexed x) (ansBound k lam (ClockSimulation.indexReader x))) time := by
  obtain ⟨tc,htc,hc⟩ := ClockSimulation.clockStage_runs_cost k lam x
  obtain ⟨tr,htr,hr⟩ := ClockSimulation.reindexStage_runs_cost S x
    (ansBound k lam (ClockSimulation.indexReader x))
  obtain ⟨tu,htu,hu⟩ := U.run S (ClockSimulation.reindexed x)
    (ansBound k lam (ClockSimulation.indexReader x))
  refine ⟨_,?_,Eval.let_ hc (Eval.append_of_wellScoped
    (Eval.let_ hr (Eval.append_of_wellScoped hu U.closed _))
    ⟨ClockSimulation.reindexStage_closed S,U.closed.mono (by omega) _⟩ _)⟩
  dsimp only [rawSimulationCost]
  omega

def parameterCost (c lam : ℕ) (x : Data) : ℕ :=
  callCost ClockProgram.clockRoute treePair x (encode (ClockSimulation.indexReader x)) x
    (boundsCost c lam (ClockSimulation.indexReader x) + esize lam + esize (ClockSimulation.indexReader x) + 3)

theorem parameterStage_runs_cost (c lam : ℕ) (x : Data) : ∃ t ≤ parameterCost c lam x,
    (parameterStage c lam).Runs x (.cons x
      (encode (registerBits c lam (ClockSimulation.indexReader x),
        originalBound lam (ClockSimulation.indexReader x)))) t := by
  obtain ⟨t,ht,hr⟩ := boundsProg_runs_cost c lam (ClockSimulation.indexReader x)
  exact call_runs_cost ClockProgram.clockRoute treePair (hardcode_wellScoped (boundsProg_closed c) _)
    x _ x _ _ _ (by change t + esize lam + esize (ClockSimulation.indexReader x) + 3 ≤ _; omega)
      rfl (hardcode_time (boundsProg_closed c) hr)

def dimensionCost (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x bounds : Data) : ℕ :=
  callCost dimensionRoute treePair (.cons x bounds)
    (encode (ClockSimulation.indexReader x,CL.Sampler.Query.dimension)) (.cons x bounds)
    (rawSimulationCost k lam U S (encode (ClockSimulation.indexReader x,CL.Sampler.Query.dimension)))

theorem dimensionStage_runs_cost (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog)
    (x bounds : Data) : ∃ t ≤ dimensionCost k lam U S x bounds,
      (dimensionStage k lam U S).Runs (.cons x bounds)
        (.cons (.cons x bounds) (dimensionResult k lam S (ClockSimulation.indexReader x))) t := by
  obtain ⟨t,ht,hr⟩ := rawSimulation_runs_cost k lam U S
    (encode (ClockSimulation.indexReader x,CL.Sampler.Query.dimension))
  obtain ⟨time,hb,hout⟩ := call_runs_cost dimensionRoute treePair
    (ClockSimulation.prog_closed k lam U S) (.cons x bounds) _ (.cons x bounds) _ _ t ht
      (by simp [dimensionRoute,encode_prod]) hr
  refine ⟨time,hb,?_⟩
  have hi : ClockSimulation.indexReader (encode
      (ClockSimulation.indexReader x,CL.Sampler.Query.dimension)) = ClockSimulation.indexReader x := readNat_encode _
  have he : ClockSimulation.reindexed (encode (ClockSimulation.indexReader x,CL.Sampler.Query.dimension)) =
      encode (2^ClockSimulation.indexReader x,CL.Sampler.Query.dimension) := ClockSimulation.reindexed_cons _ _
  simpa only [treePair_apply,hi,he,dimensionResult,dimensionStage] using hout

def crossCost (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog) (x : Data) : ℕ :=
  parameterCost c lam x + dimensionCost k lam U S x
    (encode (registerBits c lam (ClockSimulation.indexReader x),originalBound lam (ClockSimulation.indexReader x))) +
    finalCost k lam U D (preparedData c k lam S x) + 2

/-- A compositional cost bound for every raw input, without source halting assumptions. -/
theorem crossProg_haltsWithin (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog) (x : Data) :
    HaltsWithin (crossProg c k lam U S D) x (crossCost c k lam U S D x) := by
  obtain ⟨t₁,ht₁,h₁⟩ := parameterStage_runs_cost c lam x
  obtain ⟨t₂,ht₂,h₂⟩ := dimensionStage_runs_cost k lam U S x
    (encode (registerBits c lam (ClockSimulation.indexReader x),originalBound lam (ClockSimulation.indexReader x)))
  obtain ⟨r,t₃,ht₃,h₃⟩ := finalStage_haltsWithin k lam U D (preparedData c k lam S x)
  refine ⟨r,_,?_,Eval.let_ h₁ (Eval.append_of_wellScoped
    (Eval.let_ h₂ (Eval.append_of_wellScoped h₃ (finalStage_closed k lam U D) _))
    ⟨dimensionStage_closed k lam U S,(finalStage_closed k lam U D).mono (by omega) _⟩ _)⟩
  dsimp only [crossCost]
  omega

end MIPRE.Introspection.SourceCompiler

end

end

/- MIPRE.Foundations.Introspection.PrefixLaw -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual probability law of a CL prefix

The weight is the pushforward of the uniform computational seed. Its Born
and normalized-trace descriptions are proved, rather than supplied as extra
premises. Restriction to the actual prefix image is a normalized distribution.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

section Readout

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- The law of a function of a uniform finite seed. -/
def readoutWeight (f : I → X) (x : X) : ℝ :=
  SampledGame.dist f (fun _ => ()) x ()

theorem readoutWeight_eq_card (f : I → X) (x : X) :
    readoutWeight f x = ((univ.filter (fun i => f i = x)).card : ℝ) / Fintype.card I := by
  simp only [readoutWeight, SampledGame.dist_eq_card, and_true]

theorem readoutWeight_nonneg (f : I → X) (x : X) : 0 ≤ readoutWeight f x :=
  SampledGame.dist_nonneg f (fun _ => ()) x ()

theorem sum_readoutWeight [Nonempty I] (f : I → X) : ∑ x, readoutWeight f x = 1 := by
  simpa only [readoutWeight, Fintype.sum_unique] using SampledGame.sum_dist f (fun _ => ())

theorem readout_const_unit : readout (fun _ : I => ()) () = 1 := by
  ext i j
  simp [readout]

/-- The squared norm selected by a prefix projector is its actual uniform
seed probability. -/
theorem stateSqNorm_registerEPR_readout (f : I → X) (x : X) :
    stateSqNorm (registerEPR I) (readout f x) = readoutWeight f x := by
  rw [stateSqNorm_eq_qform, (readout_isPVM f).isSelfAdjoint, (readout_isPVM f).idem]
  change bornProb (registerEPR I) (readout f x) 1 = _
  rw [← readout_const_unit, bornProb_registerEPR_readout]
  rfl

end Readout

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The actual possible outputs of the truncated CL sampler. -/
def prefixOutcomes (P : CL.CLFun F ι ℓ) (k : ℕ) : Finset (ι → F) :=
  univ.image (P.truncate k).eval

/-- The paper's prefix distribution, before restricting to its support. -/
def prefixWeight (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) : ℝ :=
  readoutWeight (P.truncate k).eval y

theorem prefixWeight_eq_card (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    prefixWeight P k y =
      ((univ.filter (fun z => (P.truncate k).eval z = y)).card : ℝ) / Fintype.card (ι → F) :=
  readoutWeight_eq_card _ _

theorem prefixWeight_nonneg (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    0 ≤ prefixWeight P k y := readoutWeight_nonneg _ _

theorem sum_prefixWeight (P : CL.CLFun F ι ℓ) (k : ℕ) :
    ∑ y, prefixWeight P k y = 1 := sum_readoutWeight _

theorem prefixWeight_pos_iff (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    0 < prefixWeight P k y ↔ y ∈ prefixOutcomes P k := by
  have hc : (0 : ℝ) < Fintype.card (ι → F) := by exact_mod_cast Fintype.card_pos
  rw [prefixWeight_eq_card, div_pos_iff_of_pos_right hc, Nat.cast_pos, Finset.card_pos]
  simp [prefixOutcomes, Finset.Nonempty]

theorem prefixWeight_eq_zero (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (hy : y ∉ prefixOutcomes P k) : prefixWeight P k y = 0 := by
  have hn := (prefixWeight_pos_iff P k y).not.mpr hy
  exact le_antisymm (le_of_not_gt hn) (prefixWeight_nonneg P k y)

/-- Restricting the prefix law to attainable outputs preserves normalization. -/
theorem sum_prefixWeight_supported (P : CL.CLFun F ι ℓ) (k : ℕ) :
    ∑ y : ↥(prefixOutcomes P k), prefixWeight P k y = 1 := by
  rw [Finset.sum_coe_sort]
  calc
    _ = ∑ y, prefixWeight P k y := Finset.sum_subset (subset_univ _) (by
      intro y _ hy
      exact prefixWeight_eq_zero P k y hy)
    _ = 1 := sum_prefixWeight P k

/-- The concrete honest prefix measurement has exactly the actual CL law. -/
theorem hidingPrefixOp_weight [Algebra (ZMod 2) F]
    (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    stateSqNorm (registerEPR (ι → F)) (Honest.hidingPrefixOp P k (some y)) =
      prefixWeight P k y := by
  rw [Honest.hidingPrefixOp_some]
  exact stateSqNorm_registerEPR_readout _ _

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerStep -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Retaining the next hiding label without an alphabet-size loss

We first transfer the paired same-party estimate to the exact ideal mirror.
Coarse-graining is then applied to cross-party PVM consistency, where positivity
gives a dimension-independent contraction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): an exact mirror is the vector
identity `π (πA P) ψ = π (πB R) ψ` of `ConditionalNormalizerMirror.lean`, coarse-graining is
`fibSumIn`, and the measurements are families and POVMs in the players' algebras. In the honest
step the players' algebras are the matrices over `ι → F` with entries in two algebras `𝒜` and `ℬ`
--- the register model `Ξ.reg (ι → F)` is one such model, and supplies the two mirrors by
`BipartiteModel.reg_mirror` --- and an honest register operator `P`, a complex matrix, acts as
`smulKron 1 P` for either player (`conditionalIdeal_smulKron_one`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical

set_option linter.unusedSectionVars false

section Lift

variable {R α : Type*} [Ring R] [Algebra ℂ R] [Fintype α] [DecidableEq α]
variable {I Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- Coarse-graining commutes with the embedding `P ↦ 1 ⊗ P` of register operators. -/
theorem fibSumIn_smulKron_one (P : I → Matrix α α ℂ) (f : I → Z) (z : Z) :
    fibSumIn (fun i => smulKron (1 : R) (P i)) f z = smulKron 1 (fibSumIn P f z) :=
  (smulKron_sum_right _ _ _).symm

/-- Commuting register operators embed as commuting operators. -/
theorem commute_smulKron_one {P Q : Matrix α α ℂ} (h : Commute P Q) :
    Commute (smulKron (1 : R) P) (smulKron 1 Q) := by
  show _ * _ = _ * _
  rw [smulKron_mul, smulKron_mul, h.eq]

/-- The conditional ideal of embedded register families is the embedded conditional ideal. -/
theorem conditionalIdeal_smulKron_one (P : I → Matrix α α ℂ) (Q : Y → Matrix α α ℂ)
    (f : Y → I → Z) (p : Y × Z) :
    conditionalIdeal (fun i => smulKron (1 : R) (P i)) (fun y => smulKron 1 (Q y)) f p =
      smulKron 1 (conditionalIdeal P Q f p) := by
  rw [conditionalIdeal, fibSumIn_smulKron_one, smulKron_mul, one_mul, conditionalIdeal]

end Lift

section Retain

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Exact mirror transfer followed by cross-party coarse consistency loses
no constant. No same-party coarse-distance contraction is used. -/
theorem mirror_retained_distance_le (hΨ : ‖Ψ.ψ‖ = 1)
    (P : I → 𝒜) (Q B : I → ℬ)
    (hP : IsPVMIn P) (hB : IsPVMIn B)
    (hmirror : ∀ i, Ψ.π (Ψ.πA (P i)) Ψ.ψ = Ψ.π (Ψ.πB (Q i)) Ψ.ψ) (r : I → W) :
    (∑ w, Ψ.xSqNorm (fibSumIn P r w) (fibSumIn B r w)) ≤
      ∑ i, Ψ.snorm (Ψ.πB (B i) - Ψ.πB (Q i)) ^ 2 := by
  have h := Ψ.sum_xSqNorm_fibSum_le hΨ hP hB r
  simpa only [xSqNorm_eq_bOp_distance_of_mirror Ψ _ _ _ (hmirror _)] using h

end Retain

section Conditional

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I Y Z W : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- The full ideal replacement remains valid after retaining any desired
part of the paired conditional outcome, using primitive ideal mirrors. -/
theorem conditional_coarse_ideal_replacement_retained [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] (hΨ : ‖Ψ.ψ‖ = 1)
    (M P : I → 𝒜) (R : I → ℬ) (Q : Y → 𝒜) (S : Y → ℬ)
    (B : Y × Z → ℬ) (f : Y → I → Z) (r : Y × Z → W)
    (hM : IsPVMIn M) (hP : IsPVMIn P) (hR : IsPVMIn R)
    (hQ : IsPVMIn Q) (hS : IsPVMIn S) (hB : IsPVMIn B)
    (hcA : ∀ y i, Commute (Q y) (P i)) (hcB : ∀ y i, Commute (S y) (R i))
    (hmirrorP : ∀ i, Ψ.π (Ψ.πA (P i)) Ψ.ψ = Ψ.π (Ψ.πB (R i)) Ψ.ψ)
    (hmirrorQ : ∀ y, Ψ.π (Ψ.πA (Q y)) Ψ.ψ = Ψ.π (Ψ.πB (S y)) Ψ.ψ)
    {α η ε : ℝ}
    (hfine : ∑ i, Ψ.xSqNorm (M i) (R i) ≤ ε)
    (hnorm : ∑ y, Ψ.snorm (Ψ.πB ((∑ z, B (y, z)) - S y)) ^ 2 ≤ η)
    (hconditional : ∑ p : Y × Z, Ψ.snorm
      (Ψ.πB (B p) - Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (∑ z, B (p.1, z))) ^ 2 ≤ α) :
    (∑ w, Ψ.xSqNorm (fibSumIn (conditionalIdeal P Q f) r w) (fibSumIn B r w)) ≤
      3 * α + 3 * η + 3 * ε := by
  exact (mirror_retained_distance_le Ψ hΨ (conditionalIdeal P Q f)
    (conditionalIdeal R S f) B (conditionalIdeal_isPVM P Q f hP hQ hcA) hB
    (conditionalIdeal_mirror Ψ P R Q S f hmirrorP hmirrorQ hcB) r).trans
      (conditional_coarse_ideal_replacement Ψ hΨ M R S B f hM hR hS hcB
        hfine hnorm hconditional)

end Conditional

namespace Honest

variable {F ι A PauliAnswer : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype PauliAnswer] {ℓ : ℕ}

/-- The same retention map acts correctly on the entire parsed alphabet,
including every malformed answer constructor. -/
theorem hideNextRetain_parsed (P : CL.CLFun F ι ℓ) (k : ℕ)
    (a : ParsedAnswer (ι → F) A PauliAnswer) :
    hideNextRetain (TypedEstimates.hidingNextLater P k a) =
      TypedEstimates.hidingCoarse P (k + 1) a := by
  cases a <;> rfl

/-- Retaining the next label of the paired measurement is the next coarse measurement, for a POVM
in any ordered `⋆`-ring. -/
theorem hideNextRetain_mapped (P : CL.CLFun F ι ℓ) (k : ℕ)
    {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R) (z : Option (HideLabel F ι)) :
    fibSumIn (N.map (TypedEstimates.hidingNextLater P k)).op hideNextRetain z =
      (N.map (TypedEstimates.hidingCoarse P (k + 1))).op z := by
  rw [fibSumIn, ← POVMIn.map_op, POVMIn.map_map]
  simp only [hideNextRetain_parsed]

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The actual next hiding measurement is close to the next honest fine
family. The paired bound is the normalizer estimate; the only state-specific
inputs here are exact mirrors of the primitive ideal families. -/
theorem hideCoarseOp_step_of_normalizer [StarModule ℂ 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
    [StarProper ℬ] (P : CL.CLFun F ι ℓ) (k : ℕ)
    (hk : k + 1 < ℓ) (h : P.SupportedOn univ)
    (Ψ : BipartiteModel 𝒞 (Matrix (ι → F) (ι → F) 𝒜) (Matrix (ι → F) (ι → F) ℬ))
    (hΨ : ‖Ψ.ψ‖ = 1)
    (N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hN : IsPVMIn N.op)
    (hmfine : ∀ i, Ψ.π (Ψ.πA (smulKron 1 (hideCoarseOp P k h i))) Ψ.ψ =
      Ψ.π (Ψ.πB (smulKron 1 (hideCoarseOp P k h i))) Ψ.ψ)
    (hmprefix : ∀ y, Ψ.π (Ψ.πA (smulKron 1 (hidingPrefixOp P (k + 1) y))) Ψ.ψ =
      Ψ.π (Ψ.πB (smulKron 1 (hidingPrefixOp P (k + 1) y))) Ψ.ψ)
    {δ : ℝ}
    (hpaired : ∑ p, Ψ.snorm
      (Ψ.πB ((N.map (TypedEstimates.hidingNextLater P k)).op p) -
        Ψ.πB (conditionalIdeal (fun i => smulKron 1 (hideCoarseOp P k h i))
          (fun y => smulKron 1 (hidingPrefixOp P (k + 1) y))
          (TypedEstimates.hidingNextGuarded P k) p)) ^ 2 ≤ δ) :
    (∑ z, Ψ.xSqNorm (smulKron 1 (hideCoarseOp P (k + 1) h z))
      ((N.map (TypedEstimates.hidingCoarse P (k + 1))).op z)) ≤ δ := by
  let C := conditionalIdeal (hideCoarseOp P k h) (hidingPrefixOp P (k + 1))
    (TypedEstimates.hidingNextGuarded P k)
  have hc := hidingPrefixOp_commute_coarse P k h (hideLabelCoarse P k)
  have hC : IsPVMIn C := conditionalIdeal_isPVM _ _ _
    (hideCoarseOp_isPVM P k h).toIn (hidingPrefixOp_isPVM P (k + 1)).toIn hc
  have hm (p) : Ψ.π (Ψ.πA (smulKron 1 (C p))) Ψ.ψ = Ψ.π (Ψ.πB (smulKron 1 (C p))) Ψ.ψ := by
    have he := conditionalIdeal_mirror Ψ _ _ _ _ (TypedEstimates.hidingNextGuarded P k)
      hmfine hmprefix (fun y i => commute_smulKron_one (hc y i)) p
    rwa [conditionalIdeal_smulKron_one, conditionalIdeal_smulKron_one] at he
  have hret := mirror_retained_distance_le Ψ hΨ (fun p => smulKron 1 (C p))
    (fun p => smulKron 1 (C p)) (N.map (TypedEstimates.hidingNextLater P k)).op
    hC.smulKron_one (POVMIn.isPVMIn_map hN _) hm hideNextRetain
  have hp : (∑ p, Ψ.snorm (Ψ.πB ((N.map (TypedEstimates.hidingNextLater P k)).op p) -
      Ψ.πB (smulKron 1 (C p))) ^ 2) ≤ δ := by
    simpa only [conditionalIdeal_smulKron_one, C] using hpaired
  have hret' := hret.trans hp
  simpa only [fibSumIn_smulKron_one, C, ← fibSum_eq_fibSumIn,
    hideCoarseOp_conditionalIdeal_step P k hk h, hideNextRetain_mapped] using hret'

end Honest

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.AuxiliaryRegisterBits -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact binary projection for the full-register auxiliary checks -/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryProgram
open Cost

def firstEmbedding {s Q : ℕ} (h : s ≤ Q) : Fin s ↪ Fin Q :=
  ⟨Fin.castLE h, fun _ _ he => Fin.ext (congrArg (fun i : Fin Q => i.val) he)⟩

theorem ofBits_take_first {s Q : ℕ} (h : s ≤ Q) (z : Fin Q → CL.𝔽₂) :
    CL.ofBits s ((CL.toBits z).take s) = CL.pull (firstEmbedding h) z := by
  funext i
  rw [CL.Detyping.ofBits_take_eq]
  have hi : (i : ℕ) < Q := lt_of_lt_of_le i.isLt h
  change (if (CL.toBits z).getD i false then (1 : CL.𝔽₂) else 0) = z (firstEmbedding h i)
  have he : (CL.toBits z).getD i false = decide (z (firstEmbedding h i) = 1) := by
    simp only [CL.toBits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,dite_true,Option.getD_some]
    rfl
  rw [he]
  generalize z (firstEmbedding h i) = a
  revert a
  decide

theorem toBits_push_first {s Q : ℕ} (h : s ≤ Q) (x : Fin s → CL.𝔽₂) :
    CL.toBits (CL.push (firstEmbedding h) x) = CL.toBits x ++ List.replicate (Q-s) false := by
  classical
  apply List.ext_getElem
  · simp only [CL.length_toBits,List.length_append,List.length_replicate]
    omega
  · intro i hi hi'
    by_cases hs : i < s
    · have he : (⟨i,by simpa using hi⟩ : Fin Q) = firstEmbedding h ⟨i,hs⟩ := rfl
      simp only [CL.toBits,List.getElem_ofFn,he,CL.push_apply]
      rw [List.getElem_append_left (by simpa using hs)]
      simp only [List.getElem_ofFn]
    · have hq : i < Q := by simpa using hi
      have hn : ¬ ∃ j, firstEmbedding h j = (⟨i,hq⟩ : Fin Q) := by
        rintro ⟨j,hj⟩
        have hjv := congrArg Fin.val hj
        change j.val = i at hjv
        exact hs (hjv ▸ j.isLt)
      simp only [CL.toBits,List.getElem_ofFn,CL.push,dif_neg hn]
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hs)]
      simp

/-- A full-register output equals a zero-extended source output exactly when
its suffix is zero and its retained prefix agrees. -/
theorem source_bits_iff {s Q : ℕ} (h : s ≤ Q) (y : Fin Q → CL.𝔽₂) (x : Fin s → CL.𝔽₂) :
    SourceCompiler.InSource s (CL.toBits y) ∧ (CL.toBits y).take s = CL.toBits x ↔
      y = CL.push (firstEmbedding h) x := by
  constructor
  · rintro ⟨hs,he⟩
    apply toBits_injective
    rw [toBits_push_first,SourceCompiler.InSource_padding (CL.length_toBits y) hs,he]
  · intro he
    subst y
    rw [toBits_push_first]
    simp [SourceCompiler.InSource,CL.length_toBits]

end MIPRE.Introspection.AuxiliaryProgram
end

end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerIdealMirror -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Exact EPR mirrors of the concrete honest hiding operators

Every local Weyl readout is symmetric in characteristic two. The adaptive
construction, its coordinate transports, and its coarse sums preserve that
property, even when later measurements depend on earlier outcomes.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem synOf_transpose_of_symmetric
    (w : (ι → F) → Matrix (ι → F) (ι → F) ℂ) (hw : ∀ x, (w x)ᵀ = w x)
    {J : Type*} [DecidableEq J] (f : (ι → F) → J) (j : J) :
    (synOf w f j)ᵀ = synOf w f j := by
  rw [synOf, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [proj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_smul, hw]

theorem localRead_transpose {S : Finset ι} (L : CL.RegLinear F S)
    (a : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) :
    (localRead L a)ᵀ = localRead L a := by
  rw [localRead, Matrix.transpose_mul,
    synOf_transpose_of_symmetric _ wX_transpose, synOf_transpose_of_symmetric _ wZ_transpose]
  exact (linear_measurements_commute (coordinateLinear L) (CL.lperp (coordinateLinear L))
    (by simp only [CL.ker_lperp, CL.perp_perp]; exact le_rfl) a.1 a.2).eq.symm

theorem stopHide_transpose (P : CL.CLFun F ι ℓ) (V : Finset ι) (a : HideLabel F ι) :
    (stopHide P V a)ᵀ = stopHide P V a :=
  synOf_transpose_of_symmetric _ wX_transpose _ _

/-- Adaptive branches preserve symmetry outcome by outcome; no comparison
between operators in different branches is required. -/
theorem hideRegister_transpose (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (a : HideLabel F ι) :
    (hideRegister P k V h a)ᵀ = hideRegister P k V h a := by
  induction P generalizing V k a with
  | zero => cases k <;> exact stopHide_transpose _ _ _
  | cons S L next ih =>
    cases k with
    | zero => exact stopHide_transpose _ _ _
    | succ k =>
      simp only [hideRegister]
      change registerOp _ ((∑ q ∈ univ.filter (fun q => joinHide S q = a),
        adaptiveTensor (localRead L)
          (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S) (h.2 _)) q)ᵀ) = _
      congr 1
      rw [Matrix.transpose_sum]
      apply Finset.sum_congr rfl
      intro q _
      change (localRead L q.1)ᵀ ⊗ₖ
        (hideRegister (next (coordinateInsert S q.1.1)) k (V \ S) (h.2 _) q.2)ᵀ = _
      rw [localRead_transpose, ih]
      rfl

theorem hideOp_transpose (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (a : HideLabel F ι) : (hideOp P k h a)ᵀ = hideOp P k h a := by
  change registerOp univRestriction (hideRegister P k univ h a)ᵀ = _
  rw [hideRegister_transpose]
  rfl

theorem hideCoarseOp_transpose (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (i : Option (HideLabel F ι)) :
    (hideCoarseOp P k h i)ᵀ = hideCoarseOp P k h i := by
  rw [hideCoarseOp, fibSum, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun a _ => hideOp_transpose P k h a

theorem hidingPrefixOp_transpose (P : CL.CLFun F ι ℓ) (k : ℕ) (y : Option (ι → F)) :
    (hidingPrefixOp P k y)ᵀ = hidingPrefixOp P k y := by
  exact Matrix.diagonal_transpose _

theorem hideCoarseOp_epr_mirror (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (i : Option (HideLabel F ι)) :
    aOp (hideCoarseOp P k h i) *ᵥ registerEPR (ι → F) =
      bOp (hideCoarseOp P k h i) *ᵥ registerEPR (ι → F) := by
  have he := stateVec_epr (hideCoarseOp P k h i)
  rw [hideCoarseOp_transpose, ← registerEPR_eq_weyl] at he
  exact congrArg WithLp.ofLp he

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.AuxiliaryQuotientChecks -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Hiding tests using coordinate-independent quotient comparisons

The old exact dual comparison implies the quotient comparison, preserving
honest completeness. Conversely, quotient acceptance gives the old hiding
predicate after deterministic answer decoding. Raw prefixes and tails retain
the original checks. Neither direction assumes that a claimed prefix is
attainable; obtaining legal source queries is a separate executable obligation.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryQuotient

open Finset CLChecks AuxiliaryDual
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

abbrev RegisterHideAnswer (F ι : Type*) := (ι → F) × (ι → F) × (ι → F)

def decodeHide (P : CL.CLFun F (ι) ℓ) (a : RegisterHideAnswer F ι) : RegisterHideAnswer F ι :=
  (a.1, decodeDual P a.1 a.2.1, a.2.2)

def decodeRead {A : Type*} (P : CL.CLFun F (ι) ℓ)
    (a : (ι → F) × (ι → F) × A) : (ι → F) × (ι → F) × A :=
  (a.1, decodeDual P a.1 a.2.1, a.2.2)

/-- Replace only the new dual block's representative by its quotient class. -/
def hidingNext (P : CL.CLFun F (ι) ℓ) (k : ℕ) (u v : RegisterHideAnswer F ι) : Prop :=
  P.outputPrefix k u.1 = P.outputPrefix k v.1 ∧
  CL.proj (prefixRegister P (k + 1) v.1) u.2.1 =
    CL.proj (prefixRegister P (k + 1) v.1) v.2.1 ∧
  CL.proj (prefixRegister P (k + 2) v.1)ᶜ u.2.2 =
    CL.proj (prefixRegister P (k + 2) v.1)ᶜ v.2.2 ∧
  stageDual P (k + 1) v.1 v.2.1 = stageDual P (k + 1) v.1 u.2.2

theorem hidingNext_of_legacy {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (k : ℕ) (u v : RegisterHideAnswer F ι)
    (h : CLChecks.hidingNext P k u v) : hidingNext P k u v := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have hs : CL.proj (P.factorOfPrefix (k + 1) v.1) v.2.1 =
      stageDual P (k + 1) v.1 u.2.2 := by
    rw [stageDual_apply hP]
    simpa only [factorOfPrefix_outputPrefix hP] using h.2.2.2
  have hd := congrArg (stageDual P (k + 1) v.1) hs
  change registerDual (stageLinear P (k + 1) v.1)
    (CL.proj (P.factorOfPrefix (k + 1) v.1) v.2.1) =
    registerDual (stageLinear P (k + 1) v.1)
      (registerDual (stageLinear P (k + 1) v.1) u.2.2) at hd
  rw [registerDual_proj_input _ (Subset.refl _), registerDual_idempotent] at hd
  exact hd

theorem hidingNext_sound {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) {k : ℕ} (hk : k + 1 < ℓ) (u v : RegisterHideAnswer F ι)
    (h : hidingNext P k u v) :
    CLChecks.hidingNext P k (decodeHide P u) (decodeHide P v) := by
  refine ⟨h.1, ?_, h.2.2.1, ?_⟩
  · exact proj_prefix_decodeDual_congr hP (by omega) h.1 h.2.1
  · change CL.proj (P.factorOfPrefix (k + 1) (P.outputPrefix (k + 1) v.1))
      (decodeDual P v.1 v.2.1) = dualReadout P (k + 1) v.1 u.2.2
    rw [factorOfPrefix_outputPrefix hP, proj_decodeDual hP _ _ hk,
      h.2.2.2, stageDual_apply hP]

/-- The first hiding edge uses the same quotient relaxation. -/
def hidingPauli (P : CL.CLFun F (ι) ℓ) (x : ι → F) (v : RegisterHideAnswer F ι) : Prop :=
  stageDual P 0 0 v.2.1 = stageDual P 0 0 x ∧
  CL.proj (P.factorOfPrefix 0 0)ᶜ x = CL.proj (P.factorOfPrefix 0 0)ᶜ v.2.2

theorem hidingPauli_of_legacy {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (x : ι → F) (v : RegisterHideAnswer F ι)
    (h : CLChecks.hidingPauli P x v) : hidingPauli P x v := by
  refine ⟨?_, h.2⟩
  have hs : CL.proj (P.factorOfPrefix 0 0) v.2.1 = stageDual P 0 0 x := by
    simpa only [stageDual_apply hP] using h.1
  have hd := congrArg (stageDual P 0 0) hs
  change registerDual (stageLinear P 0 0) (CL.proj (P.factorOfPrefix 0 0) v.2.1) =
    registerDual (stageLinear P 0 0) (registerDual (stageLinear P 0 0) x) at hd
  rw [registerDual_proj_input _ (Subset.refl _), registerDual_idempotent] at hd
  exact hd

theorem hidingPauli_sound {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (hℓ : 0 < ℓ) (x : ι → F) (v : RegisterHideAnswer F ι)
    (h : hidingPauli P x v) : CLChecks.hidingPauli P x (decodeHide P v) := by
  refine ⟨?_, h.2⟩
  have hp : P.outputPrefix 0 v.1 = P.outputPrefix 0 0 := by simp
  have hf := stageFactor_congr hP 0 hp
  have hd := stageDual_prefix_congr hP 0 hp
  change CL.proj (P.factorOfPrefix 0 0) (decodeDual P v.1 v.2.1) = dualReadout P 0 0 x
  rw [← hf, proj_decodeDual hP _ _ hℓ, hd, h.1, stageDual_apply hP]

/-- The final hiding/Read comparison survives the same decoding on both answers. -/
theorem hidingRead_sound {A : Type*} {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (u : RegisterHideAnswer F ι) (v : (ι → F) × (ι → F) × A)
    (h : CLChecks.hidingRead P u v) :
    CLChecks.hidingRead P (decodeHide P u) (decodeRead P v) := by
  refine ⟨h.1, ?_⟩
  change decodeDual P u.1 u.2.1 = decodeDual P v.1 v.2.1
  rw [decodeDual_prefix_congr hP h.1, h.2]

end MIPRE.Introspection.AuxiliaryQuotient
end

end

/- MIPRE.Foundations.Introspection.HonestParsedHiding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Honest hiding checks on every parsed-answer label

The adjacent Hide and terminal Hide/Read edges use the actual adaptive
operators on the common register/source space. Both ordered orientations
commute, and every rejected answer pair has zero operator product. Wrong
constructors are retained as zero effects throughout.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {F ι A PA : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A] [Fintype PA] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

/-- Consecutive hiding levels commute for all parsed labels, including wrong constructors. -/
theorem parsedHide_next_commute (w : Bool) (k : ℕ) (h : (L w).SupportedOn Finset.univ)
    (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedHideOp L D R w k h a) (parsedHideOp L D R w (k + 1) h b) := by
  cases a <;> cases b <;> simp only [parsedHideOp, Commute.zero_left, Commute.zero_right]
  exact kronecker_commute (hideOp_commute_next (L w) k h _ _) (Commute.refl _)

theorem parsedHide_next_commute_reversed (w : Bool) (k : ℕ)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedHideOp L D R w (k + 1) h a) (parsedHideOp L D R w k h b) :=
  (parsedHide_next_commute L D R w k h b a).symm

/-- The terminal hiding level commutes with the full Read measurement and its source answer. -/
theorem parsedHide_read_commute (w : Bool) (k : ℕ) (hk : ℓ ≤ k + 1)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedHideOp L D R w k h a) (parsedReadOp L D R w h b) := by
  cases a <;> cases b <;> simp only [parsedHideOp, parsedReadOp,
    Commute.zero_left, Commute.zero_right]
  exact kronecker_commute (hideOp_commute_read (L w) k hk h _ _) (Commute.one_left _)

theorem parsedRead_hide_commute (w : Bool) (k : ℕ) (hk : ℓ ≤ k + 1)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA) :
    Commute (parsedReadOp L D R w h a) (parsedHideOp L D R w k h b) :=
  (parsedHide_read_commute L D R w k hk h b a).symm

theorem aux_check_swap {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (t u : AuxType ℓ × Bool)
    (a b : ParsedAnswer (ι → F) A PA) :
    TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr u) a b =
      TypedPredicate.check L X Z projectPauli D DP (.inr u) (.inr t) b a := by
  by_cases ht : t = u <;> by_cases hab : a = b <;>
    simp [TypedPredicate.check, ht, hab, eq_comm, Bool.and_comm,
      Bool.and_left_comm]

theorem hide_next_check {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (a b : HideLabel F ι) :
    TypedPredicate.check L X Z projectPauli D DP (.inr (.hide k, w)) (.inr (.hide j, w))
      (.hide a.1 a.2.1 a.2.2) (.hide b.1 b.2.1 b.2.2) =
        decide (CLChecks.hidingNext (L w) k.val a b) := by
  have hne : k ≠ j := by intro he; have := congrArg Fin.val he; omega
  have hrev : ¬ j.val + 1 = k.val := by omega
  simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed, hk, hne, hrev]

theorem hide_read_check {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ)
    (a : HideLabel F ι) (b : ReadLabel F ι × A) :
    TypedPredicate.check L X Z projectPauli D DP (.inr (.hide k, w)) (.inr (.read, w))
      (.hide a.1 a.2.1 a.2.2) (.read b.1.1 b.1.2 b.2) =
        decide (CLChecks.hidingRead (L w) a (b.1.1, b.1.2, b.2)) := by
  simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed, hk]

/-- Rejection by the actual adjacent-Hide predicate annihilates the honest full-space product. -/
theorem parsedHide_next_reject_zero {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.hide k, w)) (.inr (.hide j, w)) a b = false) :
    parsedHideOp L D R w k.val h a * parsedHideOp L D R w j.val h b = 0 := by
  cases a <;> cases b <;> simp only [parsedHideOp, zero_mul, mul_zero]
  rename_i ya ypa xa yb ypb xb
  rw [hide_next_check L D X Z projectPauli DP w k j hk (ya, ypa, xa) (yb, ypb, xb)] at hr
  rw [← hk, ← mul_kronecker_mul,
    hideOp_reject_next_zero (L w) k.val (by omega) h _ _ (of_decide_eq_false hr),
    zero_kronecker]

theorem parsedHide_next_reject_zero_reversed {P : Type*} (X Z : P)
    (projectPauli : PA → ι → F) (DP : P → P → PA → PA → Bool)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.hide j, w)) (.inr (.hide k, w)) a b = false) :
    parsedHideOp L D R w j.val h a * parsedHideOp L D R w k.val h b = 0 := by
  have hc := parsedHide_next_commute L D R w k.val h b a
  rw [hk] at hc
  rw [← hc.eq]
  apply parsedHide_next_reject_zero L D R X Z projectPauli DP w k j hk h b a
  rw [aux_check_swap]
  exact hr

/-- Rejection by the terminal Hide/Read predicate annihilates the actual operator product. -/
theorem parsedHide_read_reject_zero {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.hide k, w)) (.inr (.read, w)) a b = false) :
    parsedHideOp L D R w k.val h a * parsedReadOp L D R w h b = 0 := by
  cases a <;> cases b <;> simp only [parsedHideOp, parsedReadOp, zero_mul, mul_zero]
  rename_i ya ypa xa yb ypb ab
  rw [hide_read_check L D X Z projectPauli DP w k hk (ya, ypa, xa) ((yb, ypb), ab)] at hr
  rw [fullReadOp, ← mul_kronecker_mul,
    hideOp_reject_read_zero (L w) k.val hk h _ _ _ (of_decide_eq_false hr), zero_kronecker]

theorem parsedRead_hide_reject_zero {P : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (k : Fin ℓ) (hk : k.val + 1 = ℓ)
    (h : (L w).SupportedOn Finset.univ) (a b : ParsedAnswer (ι → F) A PA)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.read, w)) (.inr (.hide k, w)) a b = false) :
    parsedReadOp L D R w h a * parsedHideOp L D R w k.val h b = 0 := by
  rw [(parsedRead_hide_commute L D R w k.val (by omega) h a b).eq]
  apply parsedHide_read_reject_zero L D R X Z projectPauli DP w k hk h b a
  rw [aux_check_swap]
  exact hr

end MIPRE.Introspection.Honest

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryMaskProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Fixed-width register operations for the executable hiding scan -/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryBits
open Cost Cost.PolyTimeFun LowDegree.BinaryLinear LowDegree.BinaryPolynomial

def mask : PolyTimeFun (BitStr × BitStr) BitStr :=
  (map (ite fst snd (const false))).comp zip

def complement : PolyTimeFun BitStr BitStr :=
  map (ite (PolyTimeFun.id _) (const false) (const true))

def replace : PolyTimeFun (BitStr × BitStr × BitStr) BitStr :=
  xorBitsProg.comp ((mask.comp ((complement.comp fst).pair (fst.comp snd))).pair
    (mask.comp (fst.pair (snd.comp snd))))

theorem mask_correct {n : ℕ} (S : Finset (Fin n)) (x : Fin n → CL.𝔽₂) :
    mask (CL.indicatorBits S, CL.toBits x) = CL.toBits (CL.proj S x) := by
  change ((CL.indicatorBits S).zip (CL.toBits x)).map
    (fun p => if p.1 then p.2 else false) = _
  apply List.ext_getElem
  · simp [CL.indicatorBits, CL.toBits]
  · intro i hi hj
    simp only [CL.indicatorBits, CL.toBits, List.getElem_map, List.getElem_zip,
      List.getElem_ofFn]
    by_cases h : (⟨i, by simpa [CL.toBits] using hj⟩ : Fin n) ∈ S
    · simp [CL.proj_apply, h]
    · simp [CL.proj_apply, h]

theorem complement_correct {n : ℕ} (S : Finset (Fin n)) :
    complement (CL.indicatorBits S) = CL.indicatorBits Sᶜ := by
  change (CL.indicatorBits S).map (fun b => if b then false else true) = _
  simp only [CL.indicatorBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, Finset.mem_compl]
  by_cases h : i ∈ S <;> simp [h]

theorem replace_correct {n : ℕ} (S : Finset (Fin n)) (x z : Fin n → CL.𝔽₂) :
    replace (CL.indicatorBits S, CL.toBits x, CL.toBits z) =
      CL.toBits (CL.proj Sᶜ x + CL.proj S z) := by
  change xorBits (mask (complement (CL.indicatorBits S), CL.toBits x))
    (mask (CL.indicatorBits S, CL.toBits z)) = _
  rw [complement_correct, mask_correct, mask_correct]
  exact xorBits_vectorBits _ _

theorem matrixSolve_encoding {m n : ℕ} (A : Matrix (Fin m) (Fin n) CL.𝔽₂)
    (v : Fin m → CL.𝔽₂) :
    matrixSolveProg (unary n, matrixBits A, CL.toBits v) =
      CL.toBits (vectorValue n (matrixSolveProg (unary n, matrixBits A, CL.toBits v))) := by
  have he : matrixSolveProg (unary n, matrixBits A, CL.toBits v) =
      vectorBits (typedReduce (typedBasis (columnRows A)) (v, 0)).2 := by
    change basisSolveProg (unary n,
      coordinateRows (transposeBits (unary n).length (matrixBits A)), vectorBits v) = _
    rw [length_unary, coordinateRows_matrixBits, basisSolveProg_encoding]
  rw [he]
  change vectorBits _ = vectorBits (vectorValue n (vectorBits _))
  rw [vectorValue_vectorBits]

end MIPRE.Introspection.AuxiliaryBits
end

end

/- MIPRE.Foundations.Introspection.PrefixConditioning -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Concrete adaptive prefix conditioning

The used and remaining coordinates are those selected by the actual CL
prefix. A residual operator is embedded with the concrete prefix projector.
Its ambient squared error is exactly the actual prefix weight times its
error on the remaining EPR register and the original auxiliary state.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a residual operator is a block
matrix over the remaining register with entries in any algebra, the prefix projector enters as
`smulKron M (prefixProjector P k y)`, and the split is `regSplitHom (ambientSplit _)`; the exact
error identity is the local isometry `regSplit` followed by `stateSqNorm_expand_smulKron`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical Honest
open scoped Kronecker
set_option linter.unusedSectionVars false

/-- The honest identity on the remaining register and the auxiliary algebra, split off a register
operator `Q`, is `Q ⊗ 1` read along the split. -/
theorem registerParty_kron_one {I J R 𝒜 : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    (e : I ≃ J × R) (Q : Matrix J J ℂ) :
    regSplitHom e (smulKron (1 : Matrix R R 𝒜) Q) =
      smulKron (1 : 𝒜) (registerOp e (Q ⊗ₖ (1 : Matrix R R ℂ))) := by
  ext i i'
  simp only [regSplitHom_apply, smulKron_apply, registerOp_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply]
  by_cases hr : (e i).2 = (e i').2
  · rw [hr, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one]
  · rw [Matrix.one_apply_ne hr, Matrix.one_apply_ne hr, mul_zero, zero_smul, smul_zero]

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The probability of the local used-register projector is precisely the
uniform CL prefix probability, with no conditional normalization premise. -/
theorem prefixProjector_weight (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) :
    stateSqNorm (registerEPR (CLChecks.prefixRegister P k y → F)) (prefixProjector P k y) =
      prefixWeight P k y := by
  have hw := hidingPrefixOp_weight P k y
  rw [hidingPrefixOp_factor P hP k y] at hw
  let e := ambientSplit (F := F) (CLChecks.prefixRegister P k y)
  have he : registerEPR (ι → F) =
      expVec (registerEPR (CLChecks.prefixRegister P k y → F))
        (registerEPR (↥((CLChecks.prefixRegister P k y)ᶜ) → F)) ∘ e.prodCongr e := by
    rw [← registerEPR_prod]
    exact (registerEPR_equiv e).symm
  rw [he, stateSqNorm_registerOp, stateSqNorm_expVec_kron, stateSqNorm_one_eq,
    registerEPR_norm, one_pow, mul_one] at hw
  exact hw

section Residual

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

/-- Reinsert a residual operator behind its actual adaptive prefix projector. -/
def prefixResidualOp (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F)
      (↥((CLChecks.prefixRegister P k y)ᶜ) → F) 𝒜) :
    Matrix (ι → F) (ι → F) 𝒜 :=
  regSplitHom (ambientSplit (CLChecks.prefixRegister P k y)) (smulKron M (prefixProjector P k y))

/-- The normalizer of the reinserted residual family is exactly the ambient
honest prefix projector. -/
theorem prefixResidualOp_one (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) :
    prefixResidualOp (𝒜 := 𝒜) P k y 1 = smulKron (1 : 𝒜) (hidingPrefixOp P k (some y)) := by
  rw [hidingPrefixOp_factor P hP k y]
  exact registerParty_kron_one _ _

theorem prefixProjector_eq_zero (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (hy : y ∉ prefixOutcomes P k) : prefixProjector P k y = 0 := by
  have hf (u : CLChecks.prefixRegister P k y → F) :
      (P.truncate k).eval (insertRegister (CLChecks.prefixRegister P k y) u) ≠ y := by
    intro he
    apply hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, he⟩
  ext i j
  simp [prefixProjector, readout, hf]

theorem prefixResidualOp_eq_zero (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (hy : y ∉ prefixOutcomes P k)
    (M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y M = 0 := by
  rw [prefixResidualOp, prefixProjector_eq_zero P k y hy, smulKron_zero_right, map_zero]

theorem prefixResidualOp_sum (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    {A : Type*} [Fintype A]
    (M : A → Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y (∑ a, M a) = ∑ a, prefixResidualOp P k y (M a) := by
  rw [prefixResidualOp, smulKron_sum_left, map_sum]
  rfl

theorem prefixResidualOp_sub (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M N : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y (M - N) = prefixResidualOp P k y M - prefixResidualOp P k y N := by
  rw [prefixResidualOp, prefixResidualOp, prefixResidualOp, ← map_sub, smulKron_sub_left]

theorem prefixResidualOp_mul (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F)
    (M N : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    prefixResidualOp P k y (M * N) = prefixResidualOp P k y M * prefixResidualOp P k y N := by
  rw [prefixResidualOp, prefixResidualOp, prefixResidualOp, ← map_mul, smulKron_mul]
  have hi : prefixProjector P k y * prefixProjector P k y = prefixProjector P k y :=
    (readout_isPVM _).idem y
  rw [hi]

variable {𝒞 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [StarModule ℂ 𝒜] [Ring ℬ]
  [StarRing ℬ] [Algebra ℂ ℬ] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)

/-- Exact conditional error, on the concrete complement of the used prefix
register. It holds for every prefix, including impossible ones of weight zero. -/
theorem stateSqNorm_prefixResidualOp (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F)
    (M : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    (Ξ.reg (ι → F)).stateSqNorm (prefixResidualOp P k y M) =
      prefixWeight P k y *
        (Ξ.reg (↥((CLChecks.prefixRegister P k y)ᶜ) → F)).stateSqNorm M := by
  have h := BipartiteModel.LocalIsometry.stateSqNorm_of_W_ψ
    (Ξ.regSplit_W_ψ (ambientSplit (CLChecks.prefixRegister P k y)))
    (smulKron M (prefixProjector P k y))
  rw [BipartiteModel.regSplit_ΦA_eq] at h
  rw [prefixResidualOp, h, stateSqNorm_expand_smulKron, prefixProjector_weight P hP k y]

/-- Auxiliary registers do not change the prefix distribution. -/
theorem hidingPrefixOp_registerState_weight (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F) (hΞ : ‖Ξ.ψ‖ = 1) :
    (Ξ.reg (ι → F)).stateSqNorm (smulKron (1 : 𝒜) (hidingPrefixOp P k (some y))) =
      prefixWeight P k y := by
  rw [← prefixResidualOp_one P hP k y, stateSqNorm_prefixResidualOp Ξ P hP,
    stateSqNorm_one_of_norm _ (by rw [BipartiteModel.norm_reg_ψ, hΞ]), mul_one]

theorem prefixResidual_distance (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F)
    (M N : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    (Ξ.reg (ι → F)).stateSqNorm
      (prefixResidualOp P k y M - prefixResidualOp P k y N) =
      prefixWeight P k y *
        (Ξ.reg (↥((CLChecks.prefixRegister P k y)ᶜ) → F)).stateSqNorm (M - N) := by
  rw [← prefixResidualOp_sub, stateSqNorm_prefixResidualOp Ξ P hP]

theorem prefixResidual_commutator (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) (y : ι → F)
    (M N : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    (Ξ.reg (ι → F)).stateSqNorm
      (prefixResidualOp P k y M * prefixResidualOp P k y N -
        prefixResidualOp P k y N * prefixResidualOp P k y M) =
      prefixWeight P k y *
        (Ξ.reg (↥((CLChecks.prefixRegister P k y)ᶜ) → F)).stateSqNorm (M * N - N * M) := by
  rw [← prefixResidualOp_mul, ← prefixResidualOp_mul, prefixResidual_distance Ξ P hP]

/-- Full-carrier errors are exactly weighted residual errors under the actual
CL prefix law. The residual outcome alphabet may itself depend on the prefix. -/
theorem prefixResidual_distance_sum (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) {A : (ι → F) → Type*} [∀ y, Fintype (A y)]
    (M N : (y : ι → F) → A y →
      Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    (∑ y, ∑ a, (Ξ.reg (ι → F)).stateSqNorm
      (prefixResidualOp P k y (M y a) - prefixResidualOp P k y (N y a))) =
      ∑ y, prefixWeight P k y * ∑ a,
        (Ξ.reg (↥((CLChecks.prefixRegister P k y)ᶜ) → F)).stateSqNorm (M y a - N y a) := by
  simp_rw [prefixResidual_distance Ξ P hP, Finset.mul_sum]

theorem prefixResidual_commutator_sum (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ)
    (k : ℕ) {A B : (ι → F) → Type*}
    [∀ y, Fintype (A y)] [∀ y, Fintype (B y)]
    (M : (y : ι → F) → A y →
      Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜)
    (N : (y : ι → F) → B y →
      Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ 𝒜) :
    (∑ y, ∑ a, ∑ b, (Ξ.reg (ι → F)).stateSqNorm
      (prefixResidualOp P k y (M y a) * prefixResidualOp P k y (N y b) -
        prefixResidualOp P k y (N y b) * prefixResidualOp P k y (M y a))) =
      ∑ y, prefixWeight P k y * ∑ a, ∑ b,
        (Ξ.reg (↥((CLChecks.prefixRegister P k y)ᶜ) → F)).stateSqNorm
          (M y a * N y b - N y b * M y a) := by
  simp_rw [prefixResidual_commutator Ξ P hP, Finset.mul_sum]

end Residual

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryScanStage -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # One executable Gaussian stage of the hiding prefix scan

The stage queries the next register and its matrix, solves for the claimed
component, checks the solution by matrix multiplication, and replaces exactly
that register in the seed witness. The returned prefix is the old prefix plus
the claimed new component. Every operation has an ambient polynomial bound.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryScan
open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.BinaryLinear LowDegree.BinaryPolynomial

abbrev StageInput := AuxiliarySource.Context × BitStr × BitStr
abbrev State := Bool × BitStr × BitStr

def context : PolyTimeFun StageInput AuxiliarySource.Context := fst
def claimed : PolyTimeFun StageInput BitStr := fst.comp snd
def seed : PolyTimeFun StageInput BitStr := snd.comp snd
def oldPrefix : PolyTimeFun StageInput BitStr := AuxiliarySource.inputPrefix.comp context
def stageMask (f : PolyTimeFun AuxiliarySource.Context BitStr) : PolyTimeFun StageInput BitStr :=
  f.comp context
def stageMatrix (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) : PolyTimeFun StageInput (List BitStr) :=
  m.comp context
def target (f : PolyTimeFun AuxiliarySource.Context BitStr) : PolyTimeFun StageInput BitStr :=
  AuxiliaryBits.mask.comp ((stageMask f).pair claimed)
def solution (f : PolyTimeFun AuxiliarySource.Context BitStr) (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) : PolyTimeFun StageInput BitStr :=
  matrixSolveProg.comp ((length.comp claimed).pair ((stageMatrix m).pair (target f)))

def stage (f : PolyTimeFun AuxiliarySource.Context BitStr) (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) : PolyTimeFun StageInput State :=
  (AuxiliaryProgram.equal (applyBitsProg.comp ((stageMatrix m).pair (solution f m))) (target f)).pair
    ((xorBitsProg.comp (oldPrefix.pair (target f))).pair
      (AuxiliaryBits.replace.comp ((stageMask f).pair (seed.pair (solution f m)))))

set_option backward.isDefEq.respectTransparency false in
theorem stage_correct (f : PolyTimeFun AuxiliarySource.Context BitStr) (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context) {n : ℕ}
    (S : Finset (Fin n)) (L : (Fin n → CL.𝔽₂) →ₗ[CL.𝔽₂] (Fin n → CL.𝔽₂))
    (u y x : Fin n → CL.𝔽₂)
    (hu : AuxiliarySource.inputPrefix ctx = CL.toBits u)
    (hS : f ctx = CL.indicatorBits S)
    (hL : m ctx = matrixBits (LinearMap.toMatrix' L)) :
    stage f m (ctx, CL.toBits y, CL.toBits x) =
      let v := CL.proj S y
      let z := AuxiliaryPrefix.solveStage L v
      (decide (L z = v), CL.toBits (u + v), CL.toBits (CL.proj Sᶜ x + CL.proj S z)) := by
  have ht : target f (ctx, CL.toBits y, CL.toBits x) = CL.toBits (CL.proj S y) := by
    change AuxiliaryBits.mask (f ctx, CL.toBits y) = _
    rw [hS, AuxiliaryBits.mask_correct]
  have hz : solution f m (ctx, CL.toBits y, CL.toBits x) =
      CL.toBits (AuxiliaryPrefix.solveStage L (CL.proj S y)) := by
    change matrixSolveProg (unary (CL.toBits y).length,
      m ctx, target f (ctx, CL.toBits y, CL.toBits x)) = _
    rw [CL.length_toBits, hL, ht, AuxiliaryBits.matrixSolve_encoding]
    rfl
  have hm : applyBits (matrixBits (LinearMap.toMatrix' L))
      (CL.toBits (AuxiliaryPrefix.solveStage L (CL.proj S y))) =
        CL.toBits (L (AuxiliaryPrefix.solveStage L (CL.proj S y))) := by
    change applyBits (matrixBits (LinearMap.toMatrix' L))
      (vectorBits (AuxiliaryPrefix.solveStage L (CL.proj S y))) =
      vectorBits (L (AuxiliaryPrefix.solveStage L (CL.proj S y)))
    rw [applyBits_matrixBits]
    congr 1
    exact congrArg (fun f => f (AuxiliaryPrefix.solveStage L (CL.proj S y)))
      (Matrix.toLin'_toMatrix' L)
  simp only [stage, pair_apply, AuxiliaryProgram.equal, ap₂_apply, comp_apply,
    encoded_apply, treeEq_apply]
  change (decide (encode (applyBits (m ctx)
    (solution f m (ctx, CL.toBits y, CL.toBits x))) =
      encode (target f (ctx, CL.toBits y, CL.toBits x))),
    xorBits (AuxiliarySource.inputPrefix ctx) (target f (ctx, CL.toBits y, CL.toBits x)),
    AuxiliaryBits.replace (f ctx, CL.toBits x,
      solution f m (ctx, CL.toBits y, CL.toBits x))) = _
  have hadd : xorBits (CL.toBits u) (CL.toBits (CL.proj S y)) =
      CL.toBits (u + CL.proj S y) := xorBits_vectorBits _ _
  rw [hL, hS, hu, hz, ht, hm, AuxiliaryBits.replace_correct, hadd]
  simp only [encode_injective.eq_iff, AuxiliaryProgram.toBits_injective.eq_iff]

end MIPRE.Introspection.AuxiliaryScan
end

end

/- MIPRE.Foundations.Introspection.AuxiliarySamplingProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # A total clocked full-register sampling check

The program reads `(level, role, n, Q, R, s, left, right)` with binary
parameters. Both answers contain Q-bit registers; only the Introspect
register must vanish past s. The Sample seed is freely supported on the
full register. The actual source marginal query receives its first s bits
at index 2^n. A timeout or malformed source result rejects.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryProgram
open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program
open SourceCompiler (GuardInput inputIndex inputQ inputR inputDim inputLeft inputRight
  leftParts rightParts readInput)

abbrev SamplingInput := ℕ × Bool × GuardInput

def samplingLevel : PolyTimeFun SamplingInput ℕ := fst
def samplingRole : PolyTimeFun SamplingInput Bool := fst.comp snd
def samplingFields : PolyTimeFun SamplingInput GuardInput := snd.comp snd

def readRole : PolyTimeFun Data Bool := equal (PolyTimeFun.id Data) (const (encode true))

@[simp] theorem readRole_encode (w : Bool) : readRole (encode w) = w := by
  cases w <;> simp [readRole,equal]

def readSamplingInput : PolyTimeFun Data SamplingInput :=
  (readNat.comp treeHead).pair (((readRole.comp treeHead).comp treeTail).pair
    (readInput.comp (treeTail.comp treeTail)))

@[simp] theorem readSamplingInput_encode (x : SamplingInput) :
    readSamplingInput (encode x) = x := by
  rcases x with ⟨j,w,x⟩
  simp [readSamplingInput,encode_prod,readNat_encode]
  exact readRole_encode w

def SamplingReady (x : SamplingInput) : Prop :=
  1 ≤ x.1 ∧ inputDim x.2.2 ≤ inputQ x.2.2 ∧
  outerCheck x.2.2 = true ∧ pairLeft x.2.2 = true ∧ pairRight x.2.2 = true ∧
  SourceCompiler.InSource (inputDim x.2.2) (leftParts x.2.2).1 ∧
  (leftParts x.2.2).2 = (rightParts x.2.2).2

instance (x : SamplingInput) : Decidable (SamplingReady x) := inferInstanceAs (Decidable (_ ∧ _))

def samplingReady : PolyTimeFun SamplingInput Bool :=
  andCheck (ap₂ leNat (const 1) samplingLevel) <|
  (andCheck (ap₂ leNat inputDim inputQ) <|
    andCheck outerCheck <| andCheck pairLeft <| andCheck pairRight <|
      andCheck (SourceCompiler.sourceCheck.comp ((fst.comp leftParts).pair inputDim))
        (equal (snd.comp leftParts) (snd.comp rightParts))).comp samplingFields

theorem samplingReady_iff (x : SamplingInput) : samplingReady x = true ↔ SamplingReady x := by
  simp only [samplingReady,andCheck_iff,ap₂_apply,const_apply,leNat_apply,decide_eq_true_eq,
    comp_apply,samplingLevel,samplingFields,fst_apply,snd_apply,SourceCompiler.sourceCheck_iff,
    pair_apply,equal_iff,SamplingReady]

def SamplingRawReady (x : Data) : Prop :=
  x = encode (readSamplingInput x) ∧ SamplingReady (readSamplingInput x)

instance (x : Data) : Decidable (SamplingRawReady x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The marginal query contains the original seed length, not the padded length. -/
def samplingCall : PolyTimeFun SamplingInput Data :=
  let fields := samplingFields
  let z := DynamicParser.takeBits.comp (((fst.comp rightParts).comp fields).pair (inputDim.comp fields))
  encoded.comp ((inputIndex.comp fields).pair
    ((const (1 : ℕ)).pair (samplingRole.pair (samplingLevel.pair (z.pair (const ([] : BitStr)))))))

theorem samplingCall_apply (x : SamplingInput) : samplingCall x =
    encode (inputIndex x.2.2, CL.Sampler.Query.marginal (Player.ofBool x.2.1) x.1
      ((rightParts x.2.2).1.take (inputDim x.2.2))) := by
  cases hw : x.2.1 <;>
    simp [samplingCall,samplingFields,samplingRole,samplingLevel,DynamicParser.takeBits_apply,
      Player.ofBool,hw,encode_prod]
  <;> rfl

def samplingRoute : PolyTimeFun Data (Bool × Data) :=
  let call := (const true).pair (ap₂ treePair (samplingCall.comp readSamplingInput) (PolyTimeFun.id Data))
  ite (andCheck (equal (PolyTimeFun.id Data) (encoded.comp readSamplingInput))
      (samplingReady.comp readSamplingInput)) call (const (false,encode false))

theorem samplingRoute_apply (x : Data) : samplingRoute x = if SamplingRawReady x then
    (true,.cons (samplingCall (readSamplingInput x)) x) else (false,encode false) := by
  simp only [samplingRoute,PolyTimeFun.ite_apply,andCheck_iff,equal_iff,id_apply,comp_apply,
    encoded_apply,samplingReady_iff,SamplingRawReady,pair_apply,const_apply,ap₂_apply,treePair_apply]
  congr 1

def samplingExpected : PolyTimeFun SamplingInput Data :=
  ap₂ treePair (const (encode true)) (encoded.comp (DynamicParser.takeBits.comp
    (((fst.comp leftParts).comp samplingFields).pair (inputDim.comp samplingFields))))

theorem samplingExpected_apply (x : SamplingInput) : samplingExpected x =
    .cons (encode true) (encode ((leftParts x.2.2).1.take (inputDim x.2.2))) := by
  simp [samplingExpected,samplingFields,DynamicParser.takeBits_apply]

def samplingPost : PolyTimeFun (Data × Data) Data :=
  encoded.comp (equal snd (samplingExpected.comp (readSamplingInput.comp fst)))

theorem samplingPost_apply (x r : Data) : samplingPost (x,r) =
    encode (decide (r = samplingExpected (readSamplingInput x))) := by
  simp [samplingPost,equal]

def samplingProg (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) : Prog :=
  routeOneCall samplingRoute (ClockSimulation.prog k lam U S) samplingPost

def samplingResult (k lam : ℕ) (S : Prog) (x : SamplingInput) : Data :=
  clockedResult S (ClockSimulation.reindexed (samplingCall x))
    (ansBound k lam (ClockSimulation.indexReader (samplingCall x)))

set_option backward.isDefEq.respectTransparency false in
theorem samplingProg_run (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x : Data) :
    ∃ t, (samplingProg k lam U S).Runs x
      (if SamplingRawReady x then encode (decide
        (samplingResult k lam S (readSamplingInput x) = samplingExpected (readSamplingInput x)))
       else encode false) t := by
  by_cases h : SamplingRawReady x
  · obtain ⟨t,hr⟩ := ClockSimulation.prog_runs k lam U S (samplingCall (readSamplingInput x))
    obtain ⟨time,ht⟩ := routeOneCall_indirect samplingRoute (ClockSimulation.prog_closed k lam U S)
      samplingPost x _ x _ t (by rw [samplingRoute_apply,if_pos h]) hr
    refine ⟨time,?_⟩
    simpa only [samplingProg,if_pos h,samplingPost_apply,samplingResult] using ht
  · obtain ⟨t,ht⟩ := routeOneCall_direct samplingRoute (ClockSimulation.prog k lam U S)
      samplingPost x (encode false) (by rw [samplingRoute_apply,if_neg h])
    exact ⟨t,by simpa only [samplingProg,if_neg h] using ht⟩

theorem samplingProg_accepts_iff (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) (x : Data) :
    (∃ t, (samplingProg k lam U S).Runs x (encode true) t) ↔
      SamplingRawReady x ∧ samplingResult k lam S (readSamplingInput x) =
        samplingExpected (readSamplingInput x) := by
  obtain ⟨t,ht⟩ := samplingProg_run k lam U S x
  by_cases h : SamplingRawReady x
  · rw [if_pos h] at ht
    constructor
    · rintro ⟨ta,ha⟩
      exact ⟨h,of_decide_eq_true (encode_injective (ht.deterministic ha).1)⟩
    · rintro ⟨_,hr⟩
      exact ⟨t,by simpa only [hr,decide_true] using ht⟩
  · rw [if_neg h] at ht
    constructor
    · rintro ⟨ta,ha⟩
      cases encode_injective (ht.deterministic ha).1
    · rintro ⟨hr,_⟩
      exact (h hr).elim

end MIPRE.Introspection.AuxiliaryProgram
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryScanProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The fixed-depth polynomial-time Gaussian scan program

The source depth is a compiler constant (seven in introspection). Each stage
is a composition of actual polynomial-time programs. A failed stage stops
all subsequent source queries. The register width comes from the actual
claimed answer, so malformed data never causes a binary-sized allocation.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryScan
open Cost Cost.PolyTimeFun

abbrev Input := AuxiliarySource.Context × BitStr

def contextAt (ctx : AuxiliarySource.Context) (j : ℕ) (u : BitStr) : AuxiliarySource.Context :=
  (ctx.1, ctx.2.1, ctx.2.2.1, ctx.2.2.2.1, j, u)

def nextContext (k : ℕ) : PolyTimeFun (Input × State) AuxiliarySource.Context :=
  let ctx : PolyTimeFun (Input × State) AuxiliarySource.Context := fst.comp fst
  (AuxiliarySource.budget.comp ctx).pair ((AuxiliarySource.source.comp ctx).pair
    ((AuxiliarySource.index.comp ctx).pair ((AuxiliarySource.player.comp ctx).pair
      ((const (k + 1)).pair (fst.comp (snd.comp snd))))))

def advance (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ) :
    PolyTimeFun (Input × State) State :=
  ite (fst.comp snd)
    ((stage f m).comp ((nextContext k).pair
      ((snd.comp fst).pair (snd.comp (snd.comp snd)))))
    (const (false, [], []))

theorem advance_apply (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ)
    (ctx : AuxiliarySource.Context) (y : BitStr) (b : Bool) (u x : BitStr) :
    advance f m k ((ctx, y), b, u, x) =
      if b then stage f m (contextAt ctx (k + 1) u, y, x) else (false, [], []) := by
  cases b <;> rfl

def zeros : PolyTimeFun BitStr BitStr := map (const false)

theorem zeros_toBits {n : ℕ} (y : Fin n → CL.𝔽₂) :
    zeros (CL.toBits y) = CL.toBits (0 : Fin n → CL.𝔽₂) := by
  change (CL.toBits y).map (fun _ => false) = _
  simp [CL.toBits]

def program (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) : ℕ → PolyTimeFun Input State
  | 0 => (const true).pair ((zeros.comp snd).pair (zeros.comp snd))
  | k + 1 => (advance f m k).comp ((PolyTimeFun.id _).pair (program f m k))

theorem program_zero (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (ctx : AuxiliarySource.Context)
    (y : BitStr) : program f m 0 (ctx, y) = (true, zeros y, zeros y) := rfl

theorem program_succ (f : PolyTimeFun AuxiliarySource.Context BitStr)
    (m : PolyTimeFun AuxiliarySource.Context (List BitStr)) (k : ℕ)
    (ctx : AuxiliarySource.Context) (y : BitStr) :
    program f m (k + 1) (ctx, y) = advance f m k ((ctx, y), program f m k (ctx, y)) := rfl

end MIPRE.Introspection.AuxiliaryScan
end

end


