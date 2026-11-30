-- Prove2me | solution 1 for GlobalTheory.OrientedHeis.omO_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:32.119433+00:00
-- url     : https://prove2.me/submissions/c8849546-98a7-4340-9f18-6e947b124084

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmooth
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_8e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormula
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_8e.hex_4d.Thm_GlobalTheory_OrientedHeis_valTau_symplO
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.FockCompare
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.OrientedHeis
theorem _root_.solution (h : Chart θ σ) (x : RW T S) : omO S T x x = 0 := by
  have h1 : symplO S T (iotaW σ T S x) (iotaW σ T S x) = -symplO S T (iotaW σ T S x) (iotaW σ T S x) := symplO_skew _ _
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h2 := valTau_symplO h.inf τ (S := S) (T := T) (iotaW σ T S x) (iotaW σ T S x)
  have h3 : valTau θ τ (-symplO S T (iotaW σ T S x) (iotaW σ T S x)) =
      -valTau θ τ (symplO S T (iotaW σ T S x) (iotaW σ T S x)) := by
    unfold valTau
    rw [RingHom.map_neg, RingHom.map_neg, RingHom.map_neg, Complex.neg_re]
  rw [← h1, h2, h.pi_iota] at h3
  linarith
end GlobalTheory.OrientedHeis
