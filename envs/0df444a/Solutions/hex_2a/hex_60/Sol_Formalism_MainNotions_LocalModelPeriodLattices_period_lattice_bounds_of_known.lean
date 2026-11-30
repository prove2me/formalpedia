-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.period_lattice_bounds_of_known
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:31.593578+00:00
-- url     : https://prove2.me/submissions/fe761422-9d2e-41f2-aba2-d6a67f44e66d

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_d4.hex_09.Thm_Formalism_MainNotions_LocalModelPeriodLattices_dualPsiG_le_of_core
import Theorems.hex_ee.hex_72.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gdd_eq_idl
import Theorems.hex_f5.hex_eb.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mem_perLat_iff
import Theorems.hex_d6.hex_b0.Thm_Formalism_FourierDecayAlt_P_S6x2_idl_le
import Theorems.hex_34.hex_d8.Thm_Formalism_FourierDecayAlt_P_different_power_conj_stable
import Theorems.hex_51.hex_45.Thm_Formalism_FourierDecayAlt_P_twistedLatticeBetween


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (ν s : ℕ) (h1 : LaIsPeriod δ M ν s) :
    (∀ t ∈ gdd (D := D) 2 ν, t ∈ La M δ ν s) ∧
    (∀ l ∈ dualPsiG (D := D) (La M δ ν s), l ∈ gdd (D := D) (-1) (-((ν : ℤ) + 1))) := by
  have := cmE D
  have h2 : ∀ t ∈ gdd (D := D) 2 ν, t ∈ La M δ ν s := by
    intro t ht
    rw [← mem_perLat_iff δ M ν s h1]
    rw [gdd_eq_idl] at ht
    exact (Formalism.FourierDecayAlt.P.twistedLatticeBetween D.host.E _ _ s (Formalism.FourierDecayAlt.P.S6x2.idl_le D.host.E _ ν)
      (Formalism.FourierDecayAlt.P.different_power_conj_stable D.host.E _ 2 ν)).1 ht
  exact ⟨h2, dualPsiG_le_of_core _ _ h2⟩
end Formalism.MainNotions.LocalModelPeriodLattices
