-- Prove2me | Definitions.hex_88.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilledStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilledStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:04:05.184121+00:00
-- url     : https://prove2.me/theorems/88aabf0c-bd31-5bc9-a218-0cb045984e26
-- title:
--   Fock Vector Mixed Laplacian Killed Lowering Killed Statement
-- statement:
--   Definitions and structural lemmas for Fock Vector Mixed Laplacian Killed Lowering Killed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockVectorMixedLaplacianKilledLoweringKilledStatement.lean

import Mathlib
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilled
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift


