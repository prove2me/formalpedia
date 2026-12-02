-- Prove2me | Definitions.hex_ed.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocVanishOf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocVanishOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T11:08:16.642376+00:00
-- url     : https://prove2.me/theorems/ed03a51c-0343-5caf-99ea-8fdf77712f7f
-- title:
--   Loc Vanish Of
-- statement:
--   Definitions and structural lemmas for Loc Vanish Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocVanishOf.lean

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_43.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariablesStatement
import Definitions.hex_ab.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}
end GlobalTheory.CompanionTheory.LocVan
end


