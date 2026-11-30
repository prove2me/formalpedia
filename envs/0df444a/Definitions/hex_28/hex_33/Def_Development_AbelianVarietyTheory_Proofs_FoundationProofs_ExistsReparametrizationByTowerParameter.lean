-- Prove2me | Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:37:14.861393+00:00
-- url     : https://prove2.me/theorems/28334861-3766-48e3-bef3-ed419f4fd3fc
-- title:
--   Exists Reparametrization By Tower Parameter
-- statement:
--   Definitions and structural lemmas for Exists Reparametrization By Tower Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
theorem pn_pos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
def mulN : ℤ →+ ℤ := AddMonoidHom.mulLeft ((p : ℤ) ^ n)
theorem mulN_inj : Function.Injective (mulN p n) := fun a b h =>
  mul_left_cancel₀ (pn_pos p n).ne' h
theorem mulN_le (a b : ℤ) : mulN p n a ≤ mulN p n b ↔ a ≤ b :=
  mul_le_mul_iff_of_pos_left (pn_pos p n)
def vL : Lau p →+* Lau p := HahnSeries.embDomainRingHom (mulN p n) (mulN_inj p n) (mulN_le p n)
theorem vL_single (k : ℤ) (c : ℤ_[p]) : vL p n (HahnSeries.single k c) = HahnSeries.single ((p : ℤ) ^ n * k) c := by
  show HahnSeries.embDomain _ _ = _
  rw [HahnSeries.embDomain_single]; rfl
theorem bddBelow_support_primePowerComponent_coeff (a : Lau p) (j : ℤ) : BddBelow (Function.support (fun i : ℤ => a.coeff ((p : ℤ) ^ n * i + j))) := by
  by_cases ha : a = 0
  · subst ha; exact ⟨0, fun i hi => by simp at hi⟩
  · refine ⟨min 0 (a.order - j), fun i hi => ?_⟩
    have h1 := HahnSeries.order_le_of_coeff_ne_zero hi
    have h2 := pn_pos p n
    by_contra h
    push_neg at h
    have h3 : i < 0 := lt_of_lt_of_le h (min_le_left _ _)
    have h4 : i < a.order - j := lt_of_lt_of_le h (min_le_right _ _)
    have h5 : (p : ℤ) ^ n * i ≤ i := by nlinarith
    linarith
def dL (j : ℤ) (a : Lau p) : Lau p :=
  HahnSeries.ofSuppBddBelow (fun i : ℤ => a.coeff ((p : ℤ) ^ n * i + j)) (bddBelow_support_primePowerComponent_coeff p n a j)
theorem dL_coeff (j : ℤ) (a : Lau p) (i : ℤ) : (dL p n j a).coeff i = a.coeff ((p : ℤ) ^ n * i + j) := rfl
theorem dL_sub (j : ℤ) (a b : Lau p) : dL p n j (a - b) = dL p n j a - dL p n j b := by
  ext i; simp [dL_coeff]
end GlobalTheory.K5.QRoot
namespace GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
theorem dvd_dL (k : ℕ) (j : ℤ) (a : Lau p) (h : (p : Lau p) ^ k ∣ a) : (p : Lau p) ^ k ∣ dL p n j a := by
  rw [GlobalTheory.K5.Basic.natCast_pow_dvd_iff] at h ⊢
  intro i
  exact h _
theorem vL_pI_le (k : ℕ) : pI p ^ k ≤ (pI p ^ k).comap (vL p n) := by
  intro x hx
  rw [Ideal.mem_comap]
  rw [GlobalTheory.K5.Basic.mem_pI_pow] at hx ⊢
  obtain ⟨c, rfl⟩ := hx
  exact ⟨vL p n c, by rw [map_mul, map_pow, map_natCast]⟩
def vLk (k : ℕ) : O0 p →+* Lau p ⧸ pI p ^ k :=
  (Ideal.quotientMap (pI p ^ k) (vL p n) (vL_pI_le p n k)).comp (AdicCompletion.evalₐ (pI p) k).toRingHom
theorem evalₐ_factorPow {k m : ℕ} (hle : k ≤ m) (x : O0 p) :
    Ideal.Quotient.factorPow (pI p) hle (AdicCompletion.evalₐ (pI p) m x) = AdicCompletion.evalₐ (pI p) k x := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective (pI p) (Lau p) x
  simp only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, GlobalTheory.K5.Basic.mem_pI_pow]
  have := GlobalTheory.K5.Basic.seq_sub_dvd p x hle
  exact this
theorem vLk_compat {k m : ℕ} (hle : k ≤ m) :
    (Ideal.Quotient.factorPow (pI p) hle).comp (vLk p n m) = vLk p n k := by
  ext x
  simp only [vLk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← evalₐ_factorPow p hle x]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (pI p) m x)
  rw [← hy]
  simp [Ideal.Quotient.factorPow, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
def vO : O0 p →+* O0 p := AdicCompletion.liftRingHom (pI p) (vLk p n) (fun hle => vLk_compat p n hle)
theorem evalₐ_vO (k : ℕ) (x : O0 p) (y : Lau p) (hy : AdicCompletion.evalₐ (pI p) k x = Ideal.Quotient.mk _ y) :
    AdicCompletion.evalₐ (pI p) k (vO p n x) = Ideal.Quotient.mk _ (vL p n y) := by
  rw [vO, AdicCompletion.evalₐ_liftRingHom]
  simp only [vLk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hy, Ideal.quotientMap_mk]
theorem evalₐ_alg (k : ℕ) (y : Lau p) :
    AdicCompletion.evalₐ (pI p) k (algebraMap (Lau p) (O0 p) y) = Ideal.Quotient.mk _ y := by
  rw [AlgHom.commutes]; rfl
theorem vO_alg (y : Lau p) : vO p n (algebraMap (Lau p) (O0 p) y) = algebraMap (Lau p) (O0 p) (vL p n y) :=
  AdicCompletion.ext_evalₐ fun k => by rw [evalₐ_vO p n k _ y (evalₐ_alg p k y), evalₐ_alg]
theorem vO_qO : vO p n (qO p) = qO p ^ (p ^ n) := by
  rw [qO, vO_alg, vL_single, ← map_pow, HahnSeries.single_pow, one_pow]; congr 2
end GlobalTheory.K5.QRoot
namespace GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
def seqD (j : ℤ) (s : AdicCompletion.AdicCauchySequence (pI p) (Lau p)) :
    AdicCompletion.AdicCauchySequence (pI p) (Lau p) :=
  ⟨fun k => dL p n j (s.1 k), fun {m k} hmk => by
    rw [SModEq.sub_mem, ← dL_sub]
    have h1 := GlobalTheory.K5.Basic.seq_sub_dvd p s hmk
    have h2 : dL p n j (s.1 m - s.1 k) ∈ pI p ^ m := by
      rw [GlobalTheory.K5.Basic.mem_pI_pow]
      exact dvd_dL p n m j _ (dvd_sub_comm.1 h1)
    simpa using h2⟩
end GlobalTheory.K5.QRoot
namespace GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
def fY : Polynomial (O0 p) := X ^ (p ^ n) - C (qO p)
def phiInv : AdjoinRoot (fY p n) →+* O0 p :=
  AdjoinRoot.lift (vO p n) (qO p) (by simp [fY, vO_qO])
end GlobalTheory.K5.QRoot
namespace GlobalTheory.Glue
open GlobalTheory.K5 GlobalTheory.K5.QRoot
end GlobalTheory.Glue


