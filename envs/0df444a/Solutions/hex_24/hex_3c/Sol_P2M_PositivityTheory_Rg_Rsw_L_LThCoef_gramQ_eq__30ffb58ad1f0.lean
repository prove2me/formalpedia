-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Rsw_L_LThCoef_gramQ_eq__30ffb58ad1f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:08:32.953342+00:00
-- url     : https://prove2.me/submissions/b3f935f9-c135-4a59-ba05-7ee0e657d1c3

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_be.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCoefficientOfConvergence
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvIffInnerProduct
import Definitions.hex_63.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoefA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThCoef
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LThCoef
theorem _root_.solution (W : HSp D) {n : ℕ} (x : Matrix (Fin W.rank) (Fin n) D.host.E) : gramQ W x = xᴴ * (HSpace.gram W * x) := rfl
end PositivityTheory.Rg.Rsw.L.LThCoef
