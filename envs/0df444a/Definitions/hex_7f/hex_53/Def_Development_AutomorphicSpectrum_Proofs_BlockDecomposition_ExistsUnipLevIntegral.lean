-- Prove2me | Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:01.065801+00:00
-- url     : https://prove2.me/theorems/7f53a8a6-5af5-5f04-a4d1-003d5da7c5fc
-- title:
--   Exists Unip Lev Integral
-- statement:
--   Definitions and structural lemmas for Exists Unip Lev Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnipLevIntegral.lean

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin IsDedekindDomain Matrix
namespace GlobalTheory.CompanionTheory.CTFin.IwaFin
end GlobalTheory.CompanionTheory.CTFin.IwaFin


