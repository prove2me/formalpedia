-- Prove2me | Definitions.hex_de.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixer
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:55:09.186825+00:00
-- url     : https://prove2.me/theorems/ded110b0-57de-571d-94bc-64f71a505f8f
-- title:
--   Smooth Vector Compact Unipotent Fixer
-- statement:
--   Definitions and structural lemmas for Smooth Vector Compact Unipotent Fixer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothVectorCompactUnipotentFixer.lean

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_2a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormalStatement
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosedStatement
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open GroundTheory.Automorphic.GLnLocal
open scoped TensorProduct Topology
namespace GlobalTheory.CompanionTheory.Rodier.OpenBump
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.Rodier.OpenBump
end


