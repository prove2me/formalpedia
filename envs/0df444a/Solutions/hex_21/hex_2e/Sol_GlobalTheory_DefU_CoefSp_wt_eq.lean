-- Prove2me | solution 1 for GlobalTheory.DefU.CoefSp.wt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:12.54765+00:00
-- url     : https://prove2.me/submissions/8c7c5e44-b25f-407f-9f3a-621443057a3d

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_f2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAt
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensionalArchRestrictionSpaceOfWei
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_52.hex_18.Thm_GlobalTheory_DefU_hasWeightAt_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.CoefSp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU.CoefSp
theorem _root_.solution (U : GlobalTheory.DefU.AutSub E n) (lam : GlobalTheory.DefU.Wt E n)
    (hw : ∀ v : InfinitePlace E, HasWeightAt U.V v.embedding (lam v)) : (GlobalTheory.DefU.AU.mk U).wt = lam := by
  funext v
  have h := GlobalTheory.DefU.AU.HasWt.wt ((GlobalTheory.DefU.AU.hasWt_mk U v.embedding (lam v)).2 (hw v))
  rw [GlobalTheory.DefU.Wt.at_embedding] at h
  exact GlobalTheory.DefU.hasWeightAt_unique U v.embedding ((GlobalTheory.DefU.AU.hasWt_mk U _ _).1 h) (hw v)
end GlobalTheory.DefU.CoefSp
