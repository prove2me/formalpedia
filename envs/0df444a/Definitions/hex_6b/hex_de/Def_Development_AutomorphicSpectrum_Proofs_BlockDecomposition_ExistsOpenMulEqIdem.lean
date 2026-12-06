-- Prove2me | Definitions.hex_6b.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:03:07.126483+00:00
-- url     : https://prove2.me/theorems/6bdedb1f-40f9-5f0d-82c1-6888be999810
-- title:
--   Exists Open Mul Eq Idem
-- statement:
--   Definitions and structural lemmas for Exists Open Mul Eq Idem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenMulEqIdem.lean

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3e.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalVSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitNbhd
open PositivityTheory.RgEis (eSF)
section Gen
variable {R A : Type*} [CommRing R] [Nontrivial R] [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
end Gen
end GlobalTheory.CompanionTheory.UnitNbhd


