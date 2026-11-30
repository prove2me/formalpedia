-- Prove2me | Definitions.hex_8a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunction
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:31.518939+00:00
-- url     : https://prove2.me/theorems/8ae25bf1-3281-5aaa-bd07-1daf9b4dd4ef
-- title:
--   Exists Finset Span Principal Congruence Level Function
-- statement:
--   Definitions and structural lemmas for Exists Finset Span Principal Congruence Level Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetSpanPrincipalCongruenceLevelFunction.lean

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphic
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrict
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_8e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqDiscriminantPowMulEvalJInvariant
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_00.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrictStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableOfHasSomeLevelOverStatement
import Definitions.hex_9e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphicStatement
import Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOneStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_98.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSomeLevelOverOfIntegralInvariantStatement
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularDiscriminantPowMulSlashTwelveMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
noncomputable section
namespace GlobalTheory.KZ.ES.LevFin
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.LevFin.sl_ofSL_mul (X : _root_.GlobalTheory.KZ.Tower Ω ε)
    (a b : SL(2, ℤ)) (f : X.K) :
    X.sl (_root_.GlobalTheory.KZ.ofSL (a * b)) f =
      X.sl (_root_.GlobalTheory.KZ.ofSL b) (X.sl (_root_.GlobalTheory.KZ.ofSL a) f) := by
  rw [map_mul, X.sl_mul]
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.LevFin.sl_ofSL_one (X : _root_.GlobalTheory.KZ.Tower Ω ε)
    (f : X.K) : X.sl (_root_.GlobalTheory.KZ.ofSL 1) f = f := by
  rw [map_one, X.sl_one]
open scoped MatrixGroups TensorProduct in
open Matrix in
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} in
theorem _root_.GlobalTheory.KZ.ES.LevFin.lev_sl
    (X : _root_.GlobalTheory.KZ.Tower Ω ε) (M : ℕ) (g : SL(2, ℤ)) {f : X.K}
    (hf : _root_.GlobalTheory.KZ.ES.Lev X M f) :
    _root_.GlobalTheory.KZ.ES.Lev X M (X.sl (_root_.GlobalTheory.KZ.ofSL g) f) := by
  intro γ hγ
  have hc : g * γ * g⁻¹ ∈ CongruenceSubgroup.Gamma M :=
    (CongruenceSubgroup.Gamma_normal M).conj_mem γ hγ g
  have he : g * γ = (g * γ * g⁻¹) * g := by group
  rw [← _root_.GlobalTheory.KZ.ES.LevFin.sl_ofSL_mul, he, _root_.GlobalTheory.KZ.ES.LevFin.sl_ofSL_mul,
    hf _ hc]
def levSub (X : Tower Ω ε) (M : ℕ) : Subfield X.K where
  carrier := {f | Lev X M f}
  mul_mem' := by
    intro a b ha hb γ hγ
    rw [map_mul, ha γ hγ, hb γ hγ]
  one_mem' := by
    intro γ _
    rw [map_one]
  add_mem' := by
    intro a b ha hb γ hγ
    rw [map_add, ha γ hγ, hb γ hγ]
  zero_mem' := by
    intro γ _
    rw [map_zero]
  neg_mem' := by
    intro a ha γ hγ
    rw [map_neg, ha γ hγ]
  inv_mem' := by
    intro a ha γ hγ
    rw [map_inv₀, ha γ hγ]
def actE (X : Tower Ω ε) (M : ℕ) (g : SL(2, ℤ)) : levSub X M ≃+* levSub X M where
  toFun f := ⟨X.sl (ofSL g⁻¹) f, lev_sl X M g⁻¹ f.2⟩
  invFun f := ⟨X.sl (ofSL g) f, lev_sl X M g f.2⟩
  left_inv f := by
    apply Subtype.ext
    show X.sl (ofSL g) (X.sl (ofSL g⁻¹) f) = f
    rw [← sl_ofSL_mul, inv_mul_cancel, sl_ofSL_one]
  right_inv f := by
    apply Subtype.ext
    show X.sl (ofSL g⁻¹) (X.sl (ofSL g) f) = f
    rw [← sl_ofSL_mul, mul_inv_cancel, sl_ofSL_one]
  map_mul' a b := by
    apply Subtype.ext
    show X.sl (ofSL g⁻¹) ((a : X.K) * b) = X.sl (ofSL g⁻¹) a * X.sl (ofSL g⁻¹) b
    rw [map_mul]
  map_add' a b := by
    apply Subtype.ext
    show X.sl (ofSL g⁻¹) ((a : X.K) + b) = X.sl (ofSL g⁻¹) a + X.sl (ofSL g⁻¹) b
    rw [map_add]
theorem actE_apply (X : Tower Ω ε) (M : ℕ) (g : SL(2, ℤ)) (f : levSub X M) :
    ((actE X M g f : levSub X M) : X.K) = X.sl (ofSL g⁻¹) f := rfl
def act (X : Tower Ω ε) (M : ℕ) : SL(2, ℤ) →* RingAut (levSub X M) where
  toFun := actE X M
  map_one' := by
    ext f
    rw [actE_apply, inv_one, sl_ofSL_one]
    rfl
  map_mul' g h := by
    ext f
    rw [actE_apply, _root_.mul_inv_rev, sl_ofSL_mul]
    rfl
end GlobalTheory.KZ.ES.LevFin


