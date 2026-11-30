-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.global_condition_of_local_agreement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:47.286266+00:00
-- url     : https://prove2.me/submissions/9f1d7424-fdee-42b8-896a-8bd94363af8a

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_51.hex_81.Thm_Formalism_MainNotions_BridgeLemma_laIsPeriod_of
import Theorems.hex_c5.hex_44.Thm_Formalism_MainNotions_LocalModelPeriodLattices_period_lattice_unramified_of_known
import Theorems.hex_86.hex_12.Thm_Formalism_MainNotions_LocalModelPeriodLattices_unramE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (hd : ∀ p, IsDiffGen δ p) (i : ℕ) (hi : i ≤ D.R.rS + 1) : G4 δ M i :=
  period_lattice_unramified_of_known (unramE D) δ M i hi (laIsPeriod_of δ M hA hd _ 1)
end Formalism.MainNotions.BridgeLemma
