-- Prove2me | solution 1 for GlobalTheory.CentralStepEigen.aeval_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:00:18.541856+00:00
-- url     : https://prove2.me/submissions/372b3d7b-4b80-48c0-b975-55167e943d82

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
open GlobalTheory
open GlobalTheory.CentralStepEigen
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CentralStepEigen
theorem _root_.solution (T : Module.End ℂ V) (A : Submodule ℂ V) (hA : ∀ x ∈ A, T x ∈ A) (a : ℂ)
    (w : V) (hw : T w - a • w ∈ A) (f : Polynomial ℂ) :
    Polynomial.aeval T f w - f.eval a • w ∈ A := by
  have hpow : ∀ n : ℕ, (T ^ n) w - a ^ n • w ∈ A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (T ^ (n + 1)) w - a ^ (n + 1) • w = T ((T ^ n) w - a ^ n • w) + a ^ n • (T w - a • w) := by
        rw [pow_succ', Module.End.mul_apply, map_sub, map_smul, smul_sub, pow_succ, mul_smul]
        abel
      rw [e]
      exact A.add_mem (hA _ ih) (A.smul_mem _ hw)
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : Polynomial.aeval T (p + q) w - (p + q).eval a • w =
        (Polynomial.aeval T p w - p.eval a • w) + (Polynomial.aeval T q w - q.eval a • w) := by
      rw [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul]
      abel
    rw [e]
    exact A.add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, mul_smul, ← smul_sub]
    exact A.smul_mem c (hpow n)
end GlobalTheory.CentralStepEigen
