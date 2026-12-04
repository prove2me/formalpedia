-- Prove2me | Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:11:11.248206+00:00
-- url     : https://prove2.me/theorems/ea245613-2089-5844-a2fb-927a990defb2
-- title:
--   Automorphic Cusp Forms Hermitian Space Sign Twist
-- statement:
--   Definitions and structural lemmas for Automorphic Cusp Forms Hermitian Space Sign Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Theorems.hex_2c.hex_bf.Thm_GlobalTheory_Grid_continuous_ofSgn
import Theorems.hex_1d.hex_d7.Thm_GlobalTheory_Grid_continuous_ofSgn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
def ofSgnH (V : HSp D) : GA D (sgn true V) ≃ₜ GA D V where
  toEquiv := (ofSgn true V).toEquiv
  continuous_toFun := continuous_ofSgn true V
  continuous_invFun := continuous_ofSgn_symm true V
end GlobalTheory.SgnFun
end


