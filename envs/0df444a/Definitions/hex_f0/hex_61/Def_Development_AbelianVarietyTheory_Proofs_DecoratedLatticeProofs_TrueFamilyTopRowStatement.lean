-- Prove2me | Definitions.hex_f0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRowStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:19:12.089617+00:00
-- url     : https://prove2.me/theorems/f061c64f-d773-5cbd-8dd6-a1204435ea49
-- title:
--   True Family Top Row Statement
-- statement:
--   Definitions and structural lemmas for True Family Top Row Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueFamilyTopRowStatement.lean

import Mathlib
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRow
import Definitions.hex_6b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FamCol
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.MiS GlobalTheory.AdForm
attribute [local instance] Formalism.BasicNotions.Host.cmStar


