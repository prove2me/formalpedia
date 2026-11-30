-- Prove2me | Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDualStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:47:38.046231+00:00
-- url     : https://prove2.me/theorems/847372bd-5e37-5a19-a8f6-02842ac8cbb0
-- title:
--   Residual Selmer Finrank Eq Dual Statement
-- statement:
--   Definitions and structural lemmas for Residual Selmer Finrank Eq Dual Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualSelmerFinrankEqDualStatement.lean

import Mathlib
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDual
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel


