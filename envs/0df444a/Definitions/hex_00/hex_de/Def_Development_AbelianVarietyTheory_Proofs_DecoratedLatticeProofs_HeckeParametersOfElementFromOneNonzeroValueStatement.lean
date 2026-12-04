-- Prove2me | Definitions.hex_00.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeParametersOfElementFromOneNonzeroValueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeParametersOfElementFromOneNonzeroValueStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:42:35.949556+00:00
-- url     : https://prove2.me/theorems/00de30ee-a707-58bb-959b-1d8e52942aae
-- title:
--   Hecke Parameters Of Element From One Nonzero Value Statement
-- statement:
--   Definitions and structural lemmas for Hecke Parameters Of Element From One Nonzero Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeParametersOfElementFromOneNonzeroValueStatement.lean

import Mathlib
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeParametersOfElementFromOneNonzeroValue
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar


