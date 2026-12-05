-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LMuId.continuous_jn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:35:51.287315+00:00
-- url     : https://prove2.me/submissions/3c516669-dc42-482c-b18c-519dc82679da

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_83.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfiniteStatement
import Definitions.hex_d1.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_FromColsSmulApply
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LMuId
variable {D : D7} {a b r t n : ℕ}
theorem solution (hn : r + t = n) : Continuous fun z : Mx D a r × Mx D a t => jn hn z.1 z.2 := by
  have h : Continuous fun z : Mx D a r × Mx D a t => Matrix.fromCols z.1 z.2 := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    rcases k with k | k
    · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
    · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
  exact h.matrix_submatrix _ _
