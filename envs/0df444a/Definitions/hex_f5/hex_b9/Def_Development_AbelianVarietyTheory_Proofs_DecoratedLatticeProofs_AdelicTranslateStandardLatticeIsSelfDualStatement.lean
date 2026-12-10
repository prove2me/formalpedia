-- Prove2me | Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicTranslateStandardLatticeIsSelfDualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicTranslateStandardLatticeIsSelfDualStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T14:09:19.928008+00:00
-- url     : https://prove2.me/theorems/f5b97f33-48e9-5256-ac40-ecc2f2de345e
-- title:
--   Adelic Translate Standard Lattice Is Self Dual Statement
-- statement:
--   Definitions and structural lemmas for Adelic Translate Standard Lattice Is Self Dual Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicTranslateStandardLatticeIsSelfDualStatement.lean

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicTranslateStandardLatticeIsSelfDual
import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


