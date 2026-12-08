-- Prove2me | Definitions.hex_c7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardResidueEqQV
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardResidueEqQV
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:24:08.748548+00:00
-- url     : https://prove2.me/theorems/c795ced3-a5d4-55c3-9edf-679b6a7f889c
-- title:
--   Card Residue Eq QV
-- statement:
--   Definitions and structural lemmas for Card Residue Eq QV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardResidueEqQV.lean

import Mathlib
import Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
import Definitions.hex_ae.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkFiberStatement
import Definitions.hex_5a.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterBlockValue
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.BCT ValuativeRel
open PositivityTheory.Rg.BcB.F.Tail.BS
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.JacEigAt
end GlobalTheory.CompanionTheory.JacEigAt
end


