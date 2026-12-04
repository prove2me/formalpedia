-- Prove2me | Definitions.hex_a7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaProductPowAlgebraicModulusOneAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaProductPowAlgebraicModulusOneAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:39:54.62888+00:00
-- url     : https://prove2.me/theorems/a79b3c16-343e-5100-9e4e-f4ef36d87310
-- title:
--   Kappa Product Pow Algebraic Modulus One All
-- statement:
--   Definitions and structural lemmas for Kappa Product Pow Algebraic Modulus One All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaProductPowAlgebraicModulusOneAll.lean

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_50.hex_35.Thm_Formalism_L2_KerInert_AlgP_phi_mem_Qbar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
namespace GlobalTheory.KappaPowMod
def phiQ (D : D7) : D.host.E →+* TaylorLogMetric.Qbar :=
  D.host.φ₀.codRestrict TaylorLogMetric.Qbar fun x => Formalism.L2.KerInert.AlgP.phi_mem_Qbar x
end GlobalTheory.KappaPowMod


