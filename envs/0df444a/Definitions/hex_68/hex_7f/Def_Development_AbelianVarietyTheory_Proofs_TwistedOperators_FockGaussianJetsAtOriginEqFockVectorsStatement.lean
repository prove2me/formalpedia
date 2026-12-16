-- Prove2me | Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianJetsAtOriginEqFockVectorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianJetsAtOriginEqFockVectorsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:37:56.464017+00:00
-- url     : https://prove2.me/theorems/687f728b-398a-5f76-9563-dfdfdf8f9c86
-- title:
--   Fock Gaussian Jets At Origin Eq Fock Vectors Statement
-- statement:
--   Definitions and structural lemmas for Fock Gaussian Jets At Origin Eq Fock Vectors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockGaussianJetsAtOriginEqFockVectorsStatement.lean

import Mathlib
import Definitions.hex_74.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianJetsAtOriginEqFockVectors
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)


