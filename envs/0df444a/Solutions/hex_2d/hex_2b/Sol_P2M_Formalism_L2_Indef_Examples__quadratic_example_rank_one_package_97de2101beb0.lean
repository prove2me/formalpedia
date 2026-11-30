-- Prove2me | solution 1 for P2M_Formalism_L2_Indef_Examples__quadratic_example_rank_one_package_97de2101beb0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:25:58.19087+00:00
-- url     : https://prove2.me/submissions/350539cf-0963-483d-9c8b-43486494899f

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_43.hex_ae.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_KappaNormalise
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc
import Theorems.hex_56.hex_33.Thm_P2M_Formalism_L2_Indef_Examples__conjAt_6819ae325d9e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Examples₂
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open NumberField.IsCMField
namespace Formalism.L2.Indef.Examples₂
theorem _root_.solution (v0 : InfinitePlace K3) (C CH : ℝ) :
    (one.df K3 v0).WF ∧ Nonempty (IndefPkg (amb (one.base K3 v0))
      (fun _ => ⟨one.df K3 v0, one.df K3 v0, one.dc K3 v0, one.sp K3 v0, scaleOf (one.num K3 v0)⟩) C CH) := by
  exact ⟨one.wf K3 v0 (conjAt v0), ⟨pkgOf rfl (coreOne v0) C CH⟩⟩
end Formalism.L2.Indef.Examples₂
