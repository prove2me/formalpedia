-- Prove2me | Definitions.hex_8c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralRedivisionTermEquivKeepsTermDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralRedivisionTermEquivKeepsTermDataStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T04:43:41.055484+00:00
-- url     : https://prove2.me/theorems/8ce7fef4-613d-5ee0-bf48-614e68b4ba13
-- title:
--   Spectral Redivision Term Equiv Keeps Term Data Statement
-- statement:
--   Definitions and structural lemmas for Spectral Redivision Term Equiv Keeps Term Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpectralRedivisionTermEquivKeepsTermDataStatement.lean

import Mathlib
import Definitions.hex_45.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralRedivisionTermEquivKeepsTermData
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.ConcreteSettingExists GlobalTheory.Mem GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar


