-- Prove2me | Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T03:21:50.906462+00:00
-- url     : https://prove2.me/theorems/2d6ca0ac-e8d7-558c-86b5-5016d834349c
-- title:
--   Exists Self Dual Siegel Weil Measures
-- statement:
--   Definitions and structural lemmas for Exists Self Dual Siegel Weil Measures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSelfDualSiegelWeilMeasures.lean

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND
section Transport
variable {V V' : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [MeasurableSpace V] [BorelSpace V] [AddCommGroup V'] [TopologicalSpace V'] [IsTopologicalAddGroup V']
    [MeasurableSpace V'] [BorelSpace V']
end Transport
section Tuples
variable {D : D7} {m r : ℕ}
def tupInv (y : Mx D m r) : Fin r → Fin m → AE D := fun a i => y i a
end Tuples
section Herm
variable {D : D7} {r : ℕ}
def hermTo (b : hermA D r) : HermR (AF D.host.F) D.sp.cm.sig r := ⟨b.1, fun a c => congrFun (congrFun b.2 a) c⟩
def hermFrom (S : HermR (AF D.host.F) D.sp.cm.sig r) : hermA D r := ⟨S.1, Matrix.ext fun a c => S.2 a c⟩
def trF (a b : Mx D r r) : AF D.host.F := Algebra.trace (AF D.host.F) (AE D) (Matrix.trace (a * b))
def pairH (ψ : AddChar (AF D.host.F) ℂ) (S T : hermA D r) : ℂ :=
  ψ (algebraMap D.host.F (AF D.host.F) (1 / 2) * trF S.1 T.1)
end Herm
end GlobalTheory.CompanionTheory.SiegelND


