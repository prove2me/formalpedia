-- Prove2me | Definitions.hex_75.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEquivariantForm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEquivariantForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:13.618615+00:00
-- url     : https://prove2.me/theorems/75e7f25c-8932-5259-8ea3-f6114a1876a4
-- title:
--   Unitary Equivariant Form
-- statement:
--   Definitions and structural lemmas for Unitary Equivariant Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryEquivariantForm.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_0c.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetLemmaHoldsStatement
import Definitions.hex_f6.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatumStatement
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantUnipotentContraction
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
namespace GlobalTheory.CompanionTheory.EqForm
section LinAlg
end LinAlg
section Smooth
variable {Γ W : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup W] [Module ℂ W]
end Smooth
section Diag
variable {L : Type} [Field L]
end Diag
end GlobalTheory.CompanionTheory.EqForm


