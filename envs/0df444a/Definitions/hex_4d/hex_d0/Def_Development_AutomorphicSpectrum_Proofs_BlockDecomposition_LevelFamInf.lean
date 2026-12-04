-- Prove2me | Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:32:12.508263+00:00
-- url     : https://prove2.me/theorems/4dd088af-f7b2-5ed4-bdd0-91ba0d4de7e3
-- title:
--   Level Fam Inf
-- statement:
--   Definitions and structural lemmas for Level Fam Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFamInf.lean

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FinConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.FC
namespace GlobalTheory.CompanionTheory.FamClP
section Generic
variable {H : Type} [Group H]
variable [TopologicalSpace H]
variable [IsTopologicalGroup H]
end Generic
section Fam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
end Fam
end GlobalTheory.CompanionTheory.FamClP
end


