-- Prove2me | Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepHermitianPairRationalSchrodingerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepHermitianPairRationalSchrodingerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:56:45.230945+00:00
-- url     : https://prove2.me/theorems/93c211c4-3751-540d-8aa3-0ac7f6a4a061
-- title:
--   Exists Weil Rep Hermitian Pair Rational Schrodinger Statement
-- statement:
--   Definitions and structural lemmas for Exists Weil Rep Hermitian Pair Rational Schrodinger Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilRepHermitianPairRationalSchrodingerStatement.lean

import Mathlib
import Definitions.hex_f4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepHermitianPairRationalSchrodinger
import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


