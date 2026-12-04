-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.isCompact_IntAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:01.583758+00:00
-- url     : https://prove2.me/submissions/16e47877-025c-43b3-8528-4efe2dfde370

import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
import Definitions.hex_f4.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NatSmulMulEq
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Theorems.hex_4b.hex_fb.Thm_PI_IwaMeasEx_Nrm_isOpen_IntAf
import Theorems.hex_e1.hex_86.Thm_PI_IwaMeasEx_Nrm_continuous_embC
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_06.hex_53.Thm_PI_IwaMeasEx_AfT_IntAf_le_sumsInt
import Theorems.hex_17.hex_1c.Thm_PI_IwaMeasEx_AfT_crd_mem
import Theorems.hex_ee.hex_8d.Thm_PI_IwaMeasEx_AfT_exists_denom
import Theorems.hex_58.hex_ce.Thm_PI_IwaMeasEx_AfT_sum_crd
import Theorems.hex_d4.hex_26.Thm_PI_IwaMeasEx_Wau_Cpt_isCompact_Bx
import Theorems.hex_dd.hex_cf.Thm_PI_IwaMeasEx_Wau_Cpt_mem_Bx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open Matrix NumberField Topology Filter MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs
  Formalism.L2.S.S7.WittLeviSubgroups Formalism.L2.S.S7.PositiveOrthantChangeOfVariables Formalism.L2.S.S7.GLOne
open scoped TensorProduct nonZeroDivisors
variable (I : AutInst)
attribute [local instance] AfT.tAf
attribute [local instance] topRing t2
attribute [local instance] mAf
attribute [local instance] borel_mAf
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution : IsCompact ((IntAf I.F I.E : Subring (AEf I)) : Set (AEf I)) := by
  let b := Module.finBasis I.F I.E
  obtain ⟨D, hD, hDb⟩ := AfT.exists_denom I b
  have hK : IsCompact ((fun c => (∑ j, b j ⊗ₜ[I.F] c j : AEf I)) '' Set.univ.pi fun _ => Wau.Cpt.Bx I D) :=
    (isCompact_univ_pi fun _ => Wau.Cpt.isCompact_Bx I D).image (continuous_embC I b)
  have hcl : IsClosed ((IntAf I.F I.E : Subring (AEf I)) : Set (AEf I)) :=
    AddSubgroup.isClosed_of_isOpen (IntAf I.F I.E).toAddSubgroup (isOpen_IntAf I)
  refine hK.of_isClosed_subset hcl fun x hx => ?_
  refine ⟨fun j => AfT.crd I b j x, fun j _ => Wau.Cpt.mem_Bx I (by omega) ?_, (AfT.sum_crd I b x).symm⟩
  rw [nsmul_eq_mul]
  exact AfT.crd_mem I b hDb (AfT.IntAf_le_sumsInt I hx) j
end PI.IwaMeasEx.Nrm
