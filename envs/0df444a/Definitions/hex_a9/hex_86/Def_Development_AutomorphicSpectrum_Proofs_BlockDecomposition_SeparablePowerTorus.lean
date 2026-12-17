-- Prove2me | Definitions.hex_a9.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparablePowerTorus
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparablePowerTorus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:36:42.647782+00:00
-- url     : https://prove2.me/theorems/a986be53-9f7b-505c-8970-24d7049fec0f
-- title:
--   Separable Power Torus
-- statement:
--   Definitions and structural lemmas for Separable Power Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparablePowerTorus.lean

import Mathlib
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_88.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSecondBlockOf
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_37.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitone
import Definitions.hex_9a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyConjDiagonal
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.MLM Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SepPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.CompanionTheory.SepPow
end


