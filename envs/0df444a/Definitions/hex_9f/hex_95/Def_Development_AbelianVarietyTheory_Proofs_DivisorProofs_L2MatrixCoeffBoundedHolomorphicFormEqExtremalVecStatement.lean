-- Prove2me | Definitions.hex_9f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2MatrixCoeffBoundedHolomorphicFormEqExtremalVecStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2MatrixCoeffBoundedHolomorphicFormEqExtremalVecStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:51:52.937418+00:00
-- url     : https://prove2.me/theorems/9f955435-466d-59ee-a29b-217c39491187
-- title:
--   L2 Matrix Coeff Bounded Holomorphic Form Eq Extremal Vec Statement
-- statement:
--   Definitions and structural lemmas for L2 Matrix Coeff Bounded Holomorphic Form Eq Extremal Vec Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2MatrixCoeffBoundedHolomorphicFormEqExtremalVecStatement.lean

import Mathlib
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2MatrixCoeffBoundedHolomorphicFormEqExtremalVec
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar


