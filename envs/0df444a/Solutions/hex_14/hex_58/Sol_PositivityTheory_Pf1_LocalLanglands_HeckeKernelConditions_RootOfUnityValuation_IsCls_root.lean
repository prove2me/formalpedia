-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.IsCls.root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:24.348903+00:00
-- url     : https://prove2.me/submissions/7d1322f4-035f-45f8-b368-d4cca6afa51d

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_ba.hex_69.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_RootOfUnityValuation_isRoot_of_zpow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
namespace IsCls
theorem _root_.solution {d : ℤ} {a b : ℂˣ} {μ : ℂ} (hd : d ≠ 0) (ha : IsCls d a μ) (hb : IsCls d b μ) :
    IsRoot (a * b⁻¹) := by
  obtain ⟨q, hq, h1⟩ := ha
  obtain ⟨p, hp, h2⟩ := hb
  have e1 : μ ^ (q * p) = ((a ^ (((q * p : ℕ) : ℤ) * d) : ℂˣ) : ℂ) := by
    rw [pow_mul, h1, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show ((q * p : ℕ) : ℤ) * d = (q : ℤ) * d * (p : ℤ) by push_cast; ring]
  have e2 : μ ^ (q * p) = ((b ^ (((q * p : ℕ) : ℤ) * d) : ℂˣ) : ℂ) := by
    rw [Nat.mul_comm q p, pow_mul, h2, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show ((p * q : ℕ) : ℤ) * d = (p : ℤ) * d * (q : ℤ) by push_cast; ring]
  have hk : ((q * p : ℕ) : ℤ) * d ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.mul_pos hq hp).ne') hd
  refine isRoot_of_zpow hk ?_
  rw [mul_zpow, inv_zpow, mul_inv_eq_one]
  exact Units.ext (e1.symm.trans e2)
end IsCls
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
