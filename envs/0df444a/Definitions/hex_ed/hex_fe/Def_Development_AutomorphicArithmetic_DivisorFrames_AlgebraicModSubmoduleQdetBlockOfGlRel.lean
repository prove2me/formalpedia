-- Prove2me | Definitions.hex_ed.hex_fe.Def_Development_AutomorphicArithmetic_DivisorFrames_AlgebraicModSubmoduleQdetBlockOfGlRel
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AlgebraicModSubmoduleQdetBlockOfGlRel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:26:26.705686+00:00
-- url     : https://prove2.me/theorems/edfe4aa3-7a0d-56dd-a5a9-e00609ff4d2f
-- title:
--   Algebraic Mod Submodule Qdet Block Of Gl Rel
-- statement:
--   Definitions and structural lemmas for Algebraic Mod Submodule Qdet Block Of Gl Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AlgebraicModSubmoduleQdetBlockOfGlRel.lean

import Mathlib
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_b8.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
import Definitions.hex_a9.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralEvalOfMonicMulIsIntegral
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ULie
open scoped TensorProduct
namespace UpperTheory.QuantumDeterminantBlockAnnihilators
open Formalism.REAL Polynomial
def stab {V : Type} [AddCommGroup V] [Module ℂ V] (M : Submodule ℂ V) :
    Subalgebra ℂ (Module.End ℂ V) where
  carrier := {a | ∀ x ∈ M, a x ∈ M}
  mul_mem' := fun ha hb x hx => ha _ (hb x hx)
  add_mem' := fun ha hb x hx => M.add_mem (ha x hx) (hb x hx)
  algebraMap_mem' := fun c x hx => M.smul_mem c hx
end UpperTheory.QuantumDeterminantBlockAnnihilators


