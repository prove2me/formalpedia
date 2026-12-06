-- Prove2me | Definitions.hex_54.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOrderBoundedHeckeSupportStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOrderBoundedHeckeSupportStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:50.100534+00:00
-- url     : https://prove2.me/theorems/54072c9e-af51-5bc5-8c27-91759a110327
-- title:
--   Det Order Bounded Hecke Support Statement
-- statement:
--   Definitions and structural lemmas for Det Order Bounded Hecke Support Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOrderBoundedHeckeSupportStatement.lean

import Mathlib
import Definitions.hex_30.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOrderBoundedHeckeSupport
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


