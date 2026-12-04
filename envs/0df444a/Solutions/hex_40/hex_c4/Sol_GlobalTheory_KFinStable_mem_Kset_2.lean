-- Prove2me | solution 2 for GlobalTheory.KFinStable.mem_Kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:37.792058+00:00
-- url     : https://prove2.me/submissions/52ae1ebf-bb01-473e-ad21-da0adbdaa367

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspaceStatement
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_83.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalInvariantSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KFinStable
variable {n : ℕ}
namespace GlobalTheory.KFinStable
theorem _root_.solution (ε : Fin n → Bool) (g : kSub ε) : ((g : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈ Kset ε :=
  ⟨(g : Matrix.unitaryGroup (Fin n) ℂ).2, g.2⟩
end GlobalTheory.KFinStable
