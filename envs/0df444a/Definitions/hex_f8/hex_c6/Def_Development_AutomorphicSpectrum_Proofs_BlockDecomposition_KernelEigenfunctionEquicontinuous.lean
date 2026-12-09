-- Prove2me | Definitions.hex_f8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuous
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuous
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T17:42:43.383177+00:00
-- url     : https://prove2.me/theorems/f8c6d3f2-f806-5b8e-a12c-0dfd36b0f975
-- title:
--   Kernel Eigenfunction Equicontinuous
-- statement:
--   Definitions and structural lemmas for Kernel Eigenfunction Equicontinuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelEigenfunctionEquicontinuous.lean

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantTotallyComplexStatement
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_d1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EnnrealRpowTwoEqSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
namespace GlobalTheory.CompanionTheory.Conc.WeightedCauchySchwarzLintegral
open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable [LocallyCompactSpace G] [SecondCountableTopology G]
end GlobalTheory.CompanionTheory.Conc.WeightedCauchySchwarzLintegral


