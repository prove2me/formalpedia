-- Prove2me | Definitions.hex_46.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ModelMap
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ModelMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:20:24.023502+00:00
-- url     : https://prove2.me/theorems/4635d550-517f-5f83-b66b-4c48964c14a2
-- title:
--   Model Map
-- statement:
--   Definitions and structural lemmas for Model Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/ModelMap.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open Loc Matrix QuadraticAlgebra
section Generic
variable {K : Type} [Field K] {Δ τ : K}
lemma starL_alg (r : K) : star (algebraMap K (Lsq K Δ) r) = algebraMap K (Lsq K Δ) r := by
  ext <;> simp
lemma sigL_mul (x y : EL Δ τ) : sigL (x * y) = sigL x * sigL y := by
  ext <;> simp [sigL, starL_alg]
end Generic
section Torus
variable {K : Type} [Field K] {Δ τ : K}
lemma ofE_mul (x y : Etau K τ) : ofE Δ (x * y) = ofE Δ x * ofE Δ y := by
  ext <;> simp [ofE]
lemma ofE_one : ofE Δ (1 : Etau K τ) = 1 := by
  ext <;> simp [ofE, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
lemma sigL_ofE (x : Etau K τ) : sigL (ofE Δ x) = ofE Δ x := by
  ext <;> simp [sigL, ofE, starL_alg]
lemma star_ofE (x : Etau K τ) : star (ofE Δ x) = ofE Δ (star x) := by
  ext <;> simp [ofE]
lemma quo_mul (a b : (Etau K τ)ˣ) : quo (a * b) = quo a * quo b := by
  simp only [quo, _root_.mul_inv_rev, Units.val_mul, star_mul]; ring
lemma quo_one : quo (1 : (Etau K τ)ˣ) = 1 := by simp [quo]
lemma quo_star (z : (Etau K τ)ˣ) : quo z * star (quo z) = 1 := by
  have e : (z : Etau K τ) * ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) = 1 := by simp
  have e' : star (z : Etau K τ) * star ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) = 1 := by
    rw [← star_mul', e, star_one]
  simp only [quo, star_mul', star_star]
  calc _ = ((z : Etau K τ) * ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ)) *
        (star (z : Etau K τ) * star ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ)) := by ring
    _ = 1 := by rw [e, e', one_mul]
variable (Δ) in

def torL (z : (Etau K τ)ˣ) : Sp Δ τ →ₗ[Lsq K Δ] Sp Δ τ where
  toFun := tor Δ z
  map_add' x y := by simp [tor, mul_add]
  map_smul' a x := by simp [tor, mul_smul_comm]
lemma tor_mul (a b : (Etau K τ)ˣ) (x : Sp Δ τ) : tor Δ (a * b) x = tor Δ a (tor Δ b x) := by
  simp [tor, quo_mul, ofE_mul, mul_assoc]
lemma tor_one (x : Sp Δ τ) : tor Δ (1 : (Etau K τ)ˣ) x = x := by
  simp [tor, quo_one, ofE_one]
lemma herm_tor (c : K) (m : EL Δ τ) (z : (Etau K τ)ˣ) (x y : Sp Δ τ) :
    herm c m (tor Δ z x) (tor Δ z y) = herm c m x y := by
  have e : ofE Δ (quo z) * star (ofE Δ (quo z)) = 1 := by
    rw [star_ofE, ← ofE_mul, quo_star, ofE_one]
  have e2 : m * (ofE Δ (quo z) * x.2) * star (sigL (ofE Δ (quo z) * y.2)) = m * x.2 * star (sigL y.2) := by
    rw [sigL_mul, sigL_ofE, star_mul']
    calc _ = (ofE Δ (quo z) * star (ofE Δ (quo z))) * (m * x.2 * star (sigL y.2)) := by ring
      _ = _ := by rw [e, one_mul]
  simp only [herm, tor, e2]
def mtor (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) (z : (Etau K τ)ˣ) :
    Matrix (Fin 3) (Fin 3) (Lsq K Δ) :=
  LinearMap.toMatrix' (P.toLinearMap ∘ₗ torL Δ z ∘ₗ P.symm.toLinearMap)
lemma mtor_mulVec (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) (z : (Etau K τ)ˣ) (u : Fin 3 → Lsq K Δ) :
    mtor P z *ᵥ u = P (tor Δ z (P.symm u)) := by
  simp only [mtor, LinearMap.toMatrix'_mulVec]
  rfl
lemma mtor_mul (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) (a b : (Etau K τ)ˣ) :
    mtor P (a * b) = mtor P a * mtor P b := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, mtor_mulVec, mtor_mulVec, mtor_mulVec, tor_mul, LinearEquiv.symm_apply_apply]
lemma mtor_one (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) : mtor P (1 : (Etau K τ)ˣ) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [mtor_mulVec, tor_one, LinearEquiv.apply_symm_apply, Matrix.one_mulVec]
lemma mtor_mem {c : K} {m : EL Δ τ} (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ))
    (hP : ∀ x y, herm c m x y = ∑ i, P x i * star (P y i)) (z : (Etau K τ)ˣ) :
    mtor P z ∈ unitaryGroup (Fin 3) (Lsq K Δ) := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext1 i j
  have h := herm_tor c m z (P.symm (Pi.single j 1)) (P.symm (Pi.single i 1))
  rw [hP, hP] at h
  simp only [LinearEquiv.apply_symm_apply] at h
  have col : ∀ j k, mtor P z k j = P (tor Δ z (P.symm (Pi.single j 1))) k := fun j k => by
    rw [← mtor_mulVec, Matrix.mulVec_single_one]
    rfl
  have r : ∑ k, (Pi.single j 1 : Fin 3 → Lsq K Δ) k * star ((Pi.single i 1 : Fin 3 → Lsq K Δ) k) = (1 : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j := by
    simp only [Pi.single_apply, Matrix.one_apply, eq_comm]
    split_ifs <;> simp_all
  rw [Matrix.mul_apply, ← r, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.star_apply, col, col, mul_comm]
end Torus
section Nat
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K') {Δ τ : K}
def spm (x : Sp Δ τ) : Sp (f Δ) (f τ) := (lmap f Δ x.1, elmap f x.2)
end Nat
section Main
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K') {Δ τ : K}
variable (Δ τ) in

def cdE : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ) where
  toFun x := ![x.1, x.2.re, x.2.im]
  invFun u := (u 0, ⟨u 1, u 2⟩)
  map_add' x y := by
    funext i; fin_cases i <;> simp
  map_smul' a x := by
    funext i; fin_cases i <;> simp
  left_inv x := by simp
  right_inv u := by
    funext i; fin_cases i <;> simp
def mA (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) : Matrix (Fin 3) (Fin 3) (Lsq K Δ) :=
  LinearMap.toMatrix' ((cdE Δ τ).symm.trans P).toLinearMap
def mB (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) : Matrix (Fin 3) (Fin 3) (Lsq K Δ) :=
  LinearMap.toMatrix' ((cdE Δ τ).symm.trans P).symm.toLinearMap
lemma mA_mB (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) : mA P * mB P = 1 := by
  rw [mA, mB, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
lemma mB_mA (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) : mB P * mA P = 1 := by
  rw [mA, mB, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
def mapP (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) :
    Sp (f Δ) (f τ) ≃ₗ[Lsq K' (f Δ)] (Fin 3 → Lsq K' (f Δ)) :=
  (cdE (f Δ) (f τ)).trans (Matrix.toLin'OfInv (M := (mB P).map (lmap f Δ)) (M' := (mA P).map (lmap f Δ))
    (by rw [← Matrix.map_mul, mB_mA, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← Matrix.map_mul, mA_mB, Matrix.map_one _ (map_zero _) (map_one _)]))
def torHom {c : K'} {Δ' τ' : K'} {m : EL Δ' τ'} (P : Sp Δ' τ' ≃ₗ[Lsq K' Δ'] (Fin 3 → Lsq K' Δ'))
    (hP : ∀ x y, herm c m x y = ∑ i, P x i * star (P y i)) : (Etau K' τ')ˣ →* U3 Δ' where
  toFun z := ⟨mtor P z, mtor_mem P hP z⟩
  map_one' := Subtype.ext (mtor_one P)
  map_mul' a b := Subtype.ext (mtor_mul P a b)
end Main
end UpperTheory.V.Z.Sym.Glob


