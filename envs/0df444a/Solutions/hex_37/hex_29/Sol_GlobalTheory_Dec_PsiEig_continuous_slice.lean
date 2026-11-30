-- Prove2me | solution 1 for GlobalTheory.Dec.PsiEig.continuous_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:25.210455+00:00
-- url     : https://prove2.me/submissions/6e0821cc-b7e3-403c-bc07-8e5c8ea8c54e

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_bd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeriesStatement
import Definitions.hex_38.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOneStatement
import Definitions.hex_55.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalyticStatement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Theorems.hex_1d.hex_c0.Thm_GlobalTheory_Dec_PsiEig_continuous_pk
import Theorems.hex_f7.hex_ae.Thm_GlobalTheory_Dec_PsiEig_pk_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution {ε : Fin n → Bool} {c : KG ε → ℂ} (hc : Continuous c)
    {G : (Mt × Mt) × Mt → ℂ} (hG : AnalyticOnNhd ℂ G (Om3 n)) {z : Mt} (hz : z ∈ U1 ε) :
    Continuous (fun k : KG ε => G (pk k, z) * c k) := by
  have h1 : Continuous (fun k : KG ε => G (pk k, z)) := continuous_iff_continuousAt.2 fun k =>
    ContinuousAt.comp (f := fun k : KG ε => (pk k, z)) (hG _ (pk_mem hz k)).continuousAt
      ((continuous_pk ε).prodMk (continuous_const (y := z))).continuousAt
  exact h1.mul hc
end GlobalTheory.Dec.PsiEig
