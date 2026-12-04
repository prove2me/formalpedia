-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ipf.Aut.Adj.rep_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:34.971172+00:00
-- url     : https://prove2.me/submissions/79b450f0-5d47-4895-b8a6-fa242dffaa07

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Theorems.hex_e7.hex_ab.Thm_GlobalTheory_T_discreteSeriesModel_unitary_irreducible_orthonormal
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ipf GlobalTheory.CompanionTheory.Ipf.Aut GlobalTheory.CompanionTheory.Ipf.Aut.Adj
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
variable {M}
namespace GlobalTheory.CompanionTheory.Ipf.Aut.Adj
theorem _root_.solution {τ : D.what₂.Tau} {g g' : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ))
    (hg' : g' ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (h : g * g' = 1) (a : M.H τ) : M.rep τ g (M.rep τ g' a) = a := by
  have hU := (GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.1
  have e : M.rep τ (g * g') = (M.rep τ g).comp (M.rep τ g') := hU.1.2 g hg g' hg'
  rw [← ContinuousLinearMap.comp_apply, ← e, h, hU.1.1]
  rfl
end GlobalTheory.CompanionTheory.Ipf.Aut.Adj
