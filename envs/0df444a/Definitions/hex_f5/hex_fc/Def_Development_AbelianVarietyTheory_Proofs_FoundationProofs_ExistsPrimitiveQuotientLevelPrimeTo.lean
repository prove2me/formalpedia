-- Prove2me | Definitions.hex_f5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveQuotientLevelPrimeTo
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveQuotientLevelPrimeTo
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:06.201408+00:00
-- url     : https://prove2.me/theorems/f5fc6361-b4f4-520a-8061-accde6251d55
-- title:
--   Exists Primitive Quotient Level Prime To
-- statement:
--   Definitions and structural lemmas for Exists Primitive Quotient Level Prime To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPrimitiveQuotientLevelPrimeTo.lean

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatDegreeMinpolyLe
import Definitions.hex_8a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunction
import Definitions.hex_a1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemClosureOfFixed
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldExpansionCoeffs
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarModStatement
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
noncomputable section
namespace GlobalTheory.KZ.ES.Quot
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
lemma hahnSeries_coeff_algebraMap_mul (c : Ω) (x : HahnSeries ℚ Ω) (r : ℚ) :
    (algebraMap Ω (HahnSeries ℚ Ω) c * x).coeff r = c * x.coeff r := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.Quot.intC_const_mul {X : _root_.GlobalTheory.KZ.Tower Ω ε}
    {V : ValuationSubring Ω} {c : Ω} (hc : c ∈ V) {f : X.K}
    (hf : _root_.GlobalTheory.KZ.ES.IntC X V f) :
    _root_.GlobalTheory.KZ.ES.IntC X V (algebraMap Ω X.K c * f) := by
  intro r
  rw [map_mul, AlgHom.commutes, hahnSeries_coeff_algebraMap_mul]
  exact V.mul_mem _ _ hc (hf r)
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.Quot.intC_add {X : _root_.GlobalTheory.KZ.Tower Ω ε}
    {V : ValuationSubring Ω} {f g : X.K}
    (hf : _root_.GlobalTheory.KZ.ES.IntC X V f) (hg : _root_.GlobalTheory.KZ.ES.IntC X V g) :
    _root_.GlobalTheory.KZ.ES.IntC X V (f + g) := by
  intro r
  rw [map_add, HahnSeries.coeff_add]
  exact V.add_mem _ _ (hf r) (hg r)
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.Quot.intC_mul {X : _root_.GlobalTheory.KZ.Tower Ω ε}
    {V : ValuationSubring Ω} {f g : X.K}
    (hf : _root_.GlobalTheory.KZ.ES.IntC X V f) (hg : _root_.GlobalTheory.KZ.ES.IntC X V g) :
    _root_.GlobalTheory.KZ.ES.IntC X V (f * g) := by
  intro r
  rw [map_mul, HahnSeries.coeff_mul]
  exact V.toSubring.sum_mem fun ij _ => V.mul_mem _ _ (hf _) (hg _)
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.Quot.intC_one {X : _root_.GlobalTheory.KZ.Tower Ω ε}
    {V : ValuationSubring Ω} : _root_.GlobalTheory.KZ.ES.IntC X V 1 := by
  intro r
  rw [map_one, HahnSeries.coeff_one]
  split_ifs
  · exact V.one_mem
  · exact V.zero_mem
def bddRing (X : Tower Ω ε) (V : ValuationSubring Ω) (M : ℕ) : Subalgebra Ω X.K where
  carrier := {x | Lev X M x ∧ ∃ c : Ω, c ≠ 0 ∧ IntC X V (algebraMap Ω X.K c * x)}
  mul_mem' := by
    rintro a b ⟨ha, c, hc, hca⟩ ⟨hb, d, hd, hdb⟩
    refine ⟨fun γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ], c * d, mul_ne_zero hc hd, ?_⟩
    have := intC_mul hca hdb
    rwa [mul_mul_mul_comm, ← map_mul] at this
  add_mem' := by
    rintro a b ⟨ha, c, hc, hca⟩ ⟨hb, d, hd, hdb⟩
    refine ⟨fun γ hγ => by rw [map_add, ha γ hγ, hb γ hγ], ?_⟩
    rcases V.mem_or_inv_mem (c / d) with h | h
    · refine ⟨c, hc, ?_⟩
      have := intC_add hca (intC_const_mul h hdb)
      rwa [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hd, ← mul_add] at this
    · refine ⟨d, hd, ?_⟩
      have := intC_add (intC_const_mul h hca) hdb
      rwa [← mul_assoc, ← map_mul, inv_div, div_mul_cancel₀ _ hc, ← mul_add] at this
  algebraMap_mem' := fun c => by
    refine ⟨fun γ _ => by rw [AlgEquiv.commutes], ?_⟩
    by_cases hc : c = 0
    · refine ⟨1, one_ne_zero, fun r => ?_⟩
      simp [hc, V.zero_mem]
    · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      exact intC_one
def rho (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) : H →* RingAut X.K where
  toFun g := (X.sl (ofSL (g : SL(2, ℤ))⁻¹)).toRingEquiv
  map_one' := by
    ext f
    simp [X.sl_one]
  map_mul' g h := by
    ext f
    show X.sl (ofSL ((g * h : H) : SL(2, ℤ))⁻¹) f = X.sl (ofSL (g : SL(2, ℤ))⁻¹) (X.sl (ofSL (h : SL(2, ℤ))⁻¹) f)
    rw [← X.sl_mul, ← map_mul, Subgroup.coe_mul, _root_.mul_inv_rev]
end GlobalTheory.KZ.ES.Quot


