-- Prove2me | Definitions.hex_f3.hex_29.Def_Development_AutomorphicArithmetic_AdelicQuotients_MatrixCoefficientBoundedByValueAtOne
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_MatrixCoefficientBoundedByValueAtOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:17:34.328929+00:00
-- url     : https://prove2.me/theorems/f329d4db-3b17-532f-9e26-89cdc9f45ca3
-- title:
--   Matrix Coefficient Bounded By Value At One
-- statement:
--   Definitions and structural lemmas for Matrix Coefficient Bounded By Value At One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MatrixCoefficientBoundedByValueAtOne.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_7d.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SqShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions UpperTheory.TP
namespace UpperTheory.MatrixCoefficientBound
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {D : Set G}
end UpperTheory.MatrixCoefficientBound


