-- Prove2me | Definitions.hex_1b.hex_be.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsUnitQuotientOfNormOneUnramifiedUltrametric
-- name    : Development_AutomorphicArithmetic_OrbitLabellings_ExistsUnitQuotientOfNormOneUnramifiedUltrametric
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:45:46.718828+00:00
-- url     : https://prove2.me/theorems/1bbefa1a-329d-50d7-af3a-feba76f23d10
-- title:
--   Exists Unit Quotient Of Norm One Unramified Ultrametric
-- statement:
--   Definitions and structural lemmas for Exists Unit Quotient Of Norm One Unramified Ultrametric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsUnitQuotientOfNormOneUnramifiedUltrametric.lean

import Mathlib
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_22.hex_a3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_Orthonormal
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_44.hex_7d.Thm_KStar_Cstarloc_restr_apply
import Theorems.hex_b6.hex_4f.Thm_KStar_Cstarloc_unitForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] KStar.Cstarloc.restr_apply
attribute [local simp] KStar.Cstarloc.unitForm_apply


set_option autoImplicit false
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (OwOK TrDual)
open Formalism.InvariantFactorPaths.G7 (UnrOK)
namespace UpperTheory.NormSurjectiveFixedIntegers
variable {K : Type} [NormedField K] [IsUltrametricDist K]
lemma nadd {a b : K} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
variable {l : ℕ} {σ : K →+* K}
def intFix (hU : UnrOK K l σ) : Subring K where
  carrier := {x | ‖x‖ ≤ 1 ∧ σ (σ x) = x}
  mul_mem' := fun {a b} ha hb => ⟨by
    rw [norm_mul]; exact mul_le_one₀ ha.1 (norm_nonneg _) hb.1, by
    rw [map_mul, map_mul, ha.2, hb.2]⟩
  one_mem' := ⟨norm_one.le, by rw [map_one, map_one]⟩
  add_mem' := fun {a b} ha hb => ⟨nadd ha.1 hb.1, by rw [map_add, map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by rw [map_zero, map_zero]⟩
  neg_mem' := fun {a} ha => ⟨by rw [norm_neg]; exact ha.1, by rw [map_neg, map_neg, ha.2]⟩
def tr (σ : K →+* K) (i : ℕ) (x : K) : K := ∑ k ∈ Finset.range i, (σ ^ (2 * k)) x
end UpperTheory.NormSurjectiveFixedIntegers


