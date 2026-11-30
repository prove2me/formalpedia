-- Prove2me | Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:24.116357+00:00
-- url     : https://prove2.me/theorems/c465d227-4ad5-5b8e-b0e4-cc7787aded53
-- title:
--   Exists Adele Equiv Of Local
-- statement:
--   Definitions and structural lemmas for Exists Adele Equiv Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
namespace GlobalTheory.NormLevelCompare
section Adeles
open Rat.HeightOneSpectrum
local instance _p2m_local_instance_c4b17eb576_15 (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
def primeCorr : HeightOneSpectrum ℤ ≃ HeightOneSpectrum (𝓞 ℚ) :=
  (primesEquiv (R := ℤ)).trans (primesEquiv (R := 𝓞 ℚ)).symm
end Adeles
section Transport
variable {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] (e : A ≃ₐ[ℚ] A')
def tr (V : Type) [AddCommGroup V] [Module ℚ V] : A ⊗[ℚ] V ≃ₗ[ℚ] A' ⊗[ℚ] V :=
  TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℚ V)
variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
@[simp] theorem tr_tmul (a : A) (x : V) : tr e V (a ⊗ₜ x) = e a ⊗ₜ x := rfl
theorem tr_smul (a : A) (x : A ⊗[ℚ] V) : tr e V (a • x) = e a • tr e V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b x => simp [smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]
theorem tr_symm_smul (a : A') (x : A' ⊗[ℚ] V) :
    (tr e V).symm (a • x) = e.symm a • (tr e V).symm x := by
  apply (tr e V).injective
  simp [tr_smul]
def cj (V : Type) [AddCommGroup V] [Module ℚ V] (g : A ⊗[ℚ] V ≃ₗ[A] A ⊗[ℚ] V) :
    A' ⊗[ℚ] V ≃ₗ[A'] A' ⊗[ℚ] V where
  toFun x := tr e V (g ((tr e V).symm x))
  invFun x := tr e V (g.symm ((tr e V).symm x))
  map_add' x y := by simp
  map_smul' a x := by simp [tr_symm_smul, tr_smul]
  left_inv x := by simp
  right_inv x := by simp
def trAlg (K : Type) [CommRing K] [Algebra ℚ K] : A ⊗[ℚ] K ≃ₐ[ℚ] A' ⊗[ℚ] K :=
  Algebra.TensorProduct.congr e AlgEquiv.refl
end Transport
section Adelic
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
def ue : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Afˣ ≃* IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Afˣ := Units.mapEquiv e.toMulEquiv
section Ideles
variable {K : Type} [Field K] [NumberField K]
def uK (K : Type) [Field K] [NumberField K] :
    (IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic K)ˣ ≃* IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Idele K := Units.mapEquiv (trAlg e K).toMulEquiv
end Ideles
section Groups
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
include he
variable [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Groups
end Adelic
section Hypotheses
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
  [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
end Hypotheses
end GlobalTheory.NormLevelCompare


