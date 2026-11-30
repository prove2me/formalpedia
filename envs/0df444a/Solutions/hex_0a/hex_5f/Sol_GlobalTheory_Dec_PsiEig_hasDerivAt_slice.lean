-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.hasDerivAt_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:40.413149+00:00
-- url     : https://prove2.me/submissions/aafef811-dafc-4c95-9562-ff8401f77f67

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_94.hex_ca.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_curve
import Theorems.hex_ad.hex_be.Thm_GlobalTheory_PhiEigenfun_hasDerivAt_curve


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiEig
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Dec.PsiEig
theorem _root_.solution {G : (Mt × Mt) × Mt → ℂ} (hG : AnalyticOnNhd ℂ G (Om3 n)) (p : Mt × Mt)
    (z X : Mt) (s : ℂ) (hs : (p, z * NormedSpace.exp (s • X)) ∈ Om3 n) :
    HasDerivAt (fun t : ℂ => G (p, z * NormedSpace.exp (t • X)))
      (Dz X G (p, z * NormedSpace.exp (s • X))) s := by
  have h := (hG _ hs).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s p).prodMk (hasDerivAt_curve z X s))
  exact h
end GlobalTheory.Dec.PsiEig
