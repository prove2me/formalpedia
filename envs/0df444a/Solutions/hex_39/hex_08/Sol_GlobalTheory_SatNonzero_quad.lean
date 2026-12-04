-- Prove2me | solution 1 for GlobalTheory.SatNonzero.quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:51.441804+00:00
-- url     : https://prove2.me/submissions/f3e26563-5456-4a03-ba70-eb238dccc332

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_3d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySatakeEqOfSameUnramifiedBaseChange
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomial
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNeZeroOfSameTransform
import Theorems.hex_c0.hex_df.Thm_GlobalTheory_SatNonzero_mon_zero
import Theorems.hex_b6.hex_7a.Thm_GlobalTheory_SatNonzero_mon_add
import Theorems.hex_eb.hex_a3.Thm_GlobalTheory_SatNonzero_mon_e
import Theorems.hex_91.hex_9a.Thm_GlobalTheory_SatNonzero_mon_ne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SatNonzero
variable {m : ℕ}
namespace GlobalTheory.SatNonzero
theorem _root_.solution (α : Fin m → ℂ) (j k : Fin m) :
    mon α (Pi.single j 1 + Pi.single k 1) + mon α (Pi.single j 1 + -Pi.single k 1) +
        mon α (Pi.single k 1 + -Pi.single j 1) + mon α (-Pi.single j 1 + -Pi.single k 1) =
      (α j + (α j)⁻¹) * (α k + (α k)⁻¹) + if j = k then 2 * (1 - α j * (α j)⁻¹) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, add_neg_cancel, mon_zero,
      mon_add _ _ _ (fun i => mul_self_nonneg _), mon_add _ _ _ (fun i => mul_self_nonneg _), mon_e, mon_ne]
    ring
  · have h0 : ∀ i, (Pi.single j (1 : ℤ) : Fin m → ℤ) i * (Pi.single k (1 : ℤ) : Fin m → ℤ) i = 0 := fun i => by
      by_cases hi : i = j
      · subst hi; rw [Pi.single_eq_of_ne hjk, mul_zero]
      · rw [Pi.single_eq_of_ne hi, zero_mul]
    rw [if_neg hjk, add_zero,
      mon_add _ _ _ (fun i => by rw [h0 i]),
      mon_add _ _ _ (fun i => by rw [Pi.neg_apply, mul_neg, h0 i, neg_zero]),
      mon_add _ _ _ (fun i => by rw [Pi.neg_apply, mul_neg, mul_comm, h0 i, neg_zero]),
      mon_add _ _ _ (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_mul_neg, h0 i]),
      mon_e, mon_e, mon_ne, mon_ne]
    ring
end GlobalTheory.SatNonzero
