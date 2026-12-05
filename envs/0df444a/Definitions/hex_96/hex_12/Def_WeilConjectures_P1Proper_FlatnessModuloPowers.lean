-- Prove2me | Definitions.hex_96.hex_12.Def_WeilConjectures_P1Proper_FlatnessModuloPowers
-- name    : WeilConjectures_P1Proper_FlatnessModuloPowers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:39:17.958578+00:00
-- url     : https://prove2.me/theorems/961228d5-f049-4b93-92bf-b768e02cd843
-- title:
--   Unramifiedness and flatness of a finite type algebra from its reductions modulo the powers of an ideal
-- statement:
--   Let $B$ be a noetherian ring, $C$ a finite type $B$-algebra, $J\subseteq B$ an ideal and $\mathfrak q$ a prime of $C$ containing $JC$.
--   - $C/JC=(B/J)\otimes_BC$ as a pushout; if $C/JC$ is formally unramified over $B/J$, then $\mathfrak q$ lies in the unramified locus of $C$ over $B$ (Kähler differentials modulo $J$ and Nakayama).
--   - Flatness of localizations of tensor products; if all $C/J^{n+1}C$ are flat over $B/J^{n+1}$, then $C_{\mathfrak q}$ is flat over $B$ (local flatness criterion).
--
--   Together these give a basic open $D(s)\ni\mathfrak q$ with $C_s$ étale over $B$.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Unramifiedness and flatness of a finite type algebra from its reductions modulo the powers of an ideal -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Quotient

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem isPushout_quotient_aux (J : Ideal B) :
    Algebra.IsPushout B C (B ⧸ J) (C ⧸ J.map (algebraMap B C)) := by
  refine Algebra.IsPushout.of_equiv (h := (inferInstance :
    Algebra.IsPushout B C (B ⧸ J) (C ⊗[B] (B ⧸ J))))
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C J).symm ?_
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply]
  change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C J).symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  rw [show algebraMap (B ⧸ J) (C ⧸ J.map (algebraMap B C)) (Ideal.Quotient.mk J x) =
    Ideal.Quotient.mk _ (algebraMap B C x) from rfl,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  change (1 : C) ⊗ₜ[B] (algebraMap B (B ⧸ J) x) = _
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]

theorem isPushout_quotient (J : Ideal B) :
    Algebra.IsPushout B (B ⧸ J) C (C ⧸ J.map (algebraMap B C)) :=
  (isPushout_quotient_aux J).symm

end Quotient

section Unramified

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

theorem mem_unramifiedLocus_of_formallyUnramified_quotient [Algebra.FiniteType B C]
    (J : Ideal B)
    (hunr : Algebra.FormallyUnramified (B ⧸ J) (C ⧸ J.map (algebraMap B C)))
    (q : PrimeSpectrum C) (hq : J.map (algebraMap B C) ≤ q.asIdeal) :
    q ∈ Algebra.unramifiedLocus B C := by
  set K := J.map (algebraMap B C)
  have hP := isPushout_quotient (C := C) J
  let e := KaehlerDifferential.tensorKaehlerEquiv B (B ⧸ J) C (C ⧸ K)
  have h1 : Subsingleton ((C ⧸ K) ⊗[C] Ω[C⁄B]) := e.toEquiv.subsingleton
  let e2 := TensorProduct.quotTensorEquivQuotSMul Ω[C⁄B] K
  have h2 : Subsingleton (Ω[C⁄B] ⧸ K • (⊤ : Submodule C Ω[C⁄B])) := e2.symm.toEquiv.subsingleton
  have htop : K • (⊤ : Submodule C Ω[C⁄B]) = ⊤ := Submodule.Quotient.subsingleton_iff.mp h2
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul K ⊤
    Module.Finite.fg_top htop.ge
  rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff,
    Module.mem_support_iff_of_finite]
  intro hann
  have hrq : r ∈ q.asIdeal := hann (Module.mem_annihilator.mpr fun ω => hr ω trivial)
  apply q.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have := q.asIdeal.sub_mem hrq (hq hr1)
  simpa using this

end Unramified

section Flat

variable {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]

theorem flat_tensor_localization (K : Ideal B)
    (hK : Module.Flat (B ⧸ K) (C ⧸ K.map (algebraMap B C))) (q : Ideal C) [q.IsPrime] :
    Module.Flat (B ⧸ K) ((B ⧸ K) ⊗[B] Localization.AtPrime q) := by
  set Cq := Localization.AtPrime q
  set K' := K.map (algebraMap B C)
  have hI : K'.map (algebraMap C Cq) = K.map (algebraMap B Cq) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e₁ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor Cq K
  let e₂ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor Cq K'
  have f1 : (algebraMap (B ⧸ K) (C ⧸ K')).Flat := RingHom.flat_algebraMap_iff.mpr hK
  have f2 : (algebraMap (C ⧸ K') (Cq ⧸ K'.map (algebraMap C Cq))).Flat :=
    RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv e₂.toLinearEquiv)
  have f3 : (Ideal.quotEquivOfEq hI).toRingHom.Flat := RingHom.Flat.of_bijective
    (Ideal.quotEquivOfEq hI).bijective
  have heq : algebraMap (B ⧸ K) (Cq ⧸ K.map (algebraMap B Cq)) =
      (Ideal.quotEquivOfEq hI).toRingHom.comp
        ((algebraMap (C ⧸ K') (Cq ⧸ K'.map (algebraMap C Cq))).comp
          (algebraMap (B ⧸ K) (C ⧸ K'))) := by
    ext b
    simp only [RingHom.coe_comp, Function.comp_apply]
    change Ideal.Quotient.mk _ (algebraMap B Cq b) =
      Ideal.quotEquivOfEq hI (Ideal.Quotient.mk _ (algebraMap C Cq (algebraMap B C b)))
    rw [Ideal.quotEquivOfEq_mk, ← IsScalarTower.algebraMap_apply]
  have hflat : Module.Flat (B ⧸ K) (Cq ⧸ K.map (algebraMap B Cq)) := by
    rw [← RingHom.flat_algebraMap_iff, heq]
    exact (f1.comp f2).comp f3
  exact Module.Flat.of_linearEquiv e₁.symm.toLinearEquiv

theorem flat_localization_of_forall_flat_quotient [IsNoetherianRing B] [Algebra.FiniteType B C]
    (J : Ideal B)
    (hflat : ∀ n : ℕ, Module.Flat (B ⧸ J ^ (n + 1)) (C ⧸ (J ^ (n + 1)).map (algebraMap B C)))
    (q : Ideal C) [q.IsPrime] (hq : J.map (algebraMap B C) ≤ q) :
    Module.Flat B (Localization.AtPrime q) := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing B C
  refine Module.Flat.of_forall_flat_quotient_pow_tensor_of_map_le_jacobson J ?_ ?_
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
      ← Localization.AtPrime.map_eq_maximalIdeal,
      IsScalarTower.algebraMap_eq B C (Localization.AtPrime q), ← Ideal.map_map]
    exact Ideal.map_mono hq
  · intro n
    cases n with
    | zero =>
      have : Subsingleton (B ⧸ J ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]; infer_instance
      have : Module.Free (B ⧸ J ^ 0) ((B ⧸ J ^ 0) ⊗[B] Localization.AtPrime q) :=
        Module.Free.of_subsingleton' _ _
      infer_instance
    | succ m => exact flat_tensor_localization (J ^ (m + 1)) (hflat m) q

end Flat

end WeilConjectures.P1Proper


