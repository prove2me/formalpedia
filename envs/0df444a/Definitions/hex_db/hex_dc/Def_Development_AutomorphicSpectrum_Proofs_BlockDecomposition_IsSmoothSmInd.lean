-- Prove2me | Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:10.794703+00:00
-- url     : https://prove2.me/theorems/dbdced7b-145b-5b64-9488-186fc6edd858
-- title:
--   Is Smooth Sm Ind
-- statement:
--   Definitions and structural lemmas for Is Smooth Sm Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothSmInd.lean

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
namespace GlobalTheory.CompanionTheory.BZFun
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
end GlobalTheory.CompanionTheory.BZFun


