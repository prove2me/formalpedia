-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.thetaChar_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:21:31.087965+00:00
-- url     : https://prove2.me/submissions/5ba9314e-6eef-452e-83a4-de8a9d74aa04

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_cc.hex_56.Thm_GlobalTheory_HalfTranslate_thetaChar_shift
import Theorems.hex_a1.hex_83.Thm_GlobalTheory_HalfTranslate_thetaChar_int
import Theorems.hex_4f.hex_30.Thm_GlobalTheory_HalfTranslate_exists_int_dot
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HalfTranslate
theorem _root_.solution (hs : τ.IsSymm) {a b a' b' : Fin g → ℂ} {m n : Fin g → ℤ} (hab : charHalf g a b)
    (hab' : charHalf g a' b') (ha : ∀ i, ∃ k : ℤ, a' i = a i + n i / 2 + k) (hb : ∀ i, ∃ k : ℤ, b' i = b i + m i / 2 + k) :
    ∃ d : ℂ, d ^ 8 = cexp (-(2 * Real.pi * I) * ((fun i => (n i : ℂ)) ⬝ᵥ τ.mulVec (fun i => (n i : ℂ)))) ∧
      ∀ z, cexp (Real.pi * I * ((fun i => (n i : ℂ)) ⬝ᵥ z)) * thetaChar τ a b (z + frac τ 2 m n) =
        d * thetaChar τ a' b' z := by
  choose k hk using ha
  choose l hl using hb
  have e0 : frac τ 2 m n = (2⁻¹ : ℂ) • (fun i => (m i : ℂ)) + τ.mulVec ((2⁻¹ : ℂ) • fun i => (n i : ℂ)) := by
    rw [frac, smul_add, Matrix.mulVec_smul]; norm_num
  have e1 : a + (2⁻¹ : ℂ) • (fun i => (n i : ℂ)) = a' + fun i => (((-k) i : ℤ) : ℂ) := by
    funext i; simp [hk]; ring
  have e2 : b + (2⁻¹ : ℂ) • (fun i => (m i : ℂ)) = b' + fun i => (((-l) i : ℤ) : ℂ) := by
    funext i; simp [hl]; ring
  obtain ⟨p, hp⟩ := exists_int_dot hab'.1 (-l)
  obtain ⟨q, hq⟩ := exists_int_dot hab.2 n
  have e3 : (fun i => (n i : ℂ)) ⬝ᵥ (fun i => (m i : ℂ)) = ((n ⬝ᵥ m : ℤ) : ℂ) := by simp [dotProduct]
  refine ⟨cexp (-(Real.pi * I) * (((fun i => (n i : ℂ)) ⬝ᵥ τ.mulVec (fun i => (n i : ℂ))) / 4 + q / 2 +
    ((n ⬝ᵥ m : ℤ) : ℂ) / 2 - p)), ?_, fun z => ?_⟩
  · rw [← Complex.exp_nat_mul]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨4 * p - 2 * q - 2 * (n ⬝ᵥ m), ?_⟩
    generalize n ⬝ᵥ m = r
    push_cast
    ring
  · rw [e0, thetaChar_shift hs, e1, e2, thetaChar_int, hp, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_add, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul, e3,
      dotProduct_comm _ b, hq]
    ring
end GlobalTheory.HalfTranslate
