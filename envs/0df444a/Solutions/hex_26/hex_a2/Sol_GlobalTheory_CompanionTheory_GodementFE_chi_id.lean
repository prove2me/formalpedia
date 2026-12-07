-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.chi_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:44.050602+00:00
-- url     : https://prove2.me/submissions/3ce1945c-49e8-44fe-9b31-435eb2362b59

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_b8.hex_76.Thm_GlobalTheory_CompanionTheory_GodementFE_chC_add
import Theorems.hex_af.hex_a6.Thm_GlobalTheory_CompanionTheory_GodementFE_chC_mul
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_CompanionTheory_GodementFE_chC_inv
import Theorems.hex_4d.hex_f7.Thm_GlobalTheory_CompanionTheory_GodementFE_chC_half
import Theorems.hex_40.hex_36.Thm_GlobalTheory_CompanionTheory_GodementFE_chC_zero_ph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (p n : ℤ) (s : ℂ) (a t : ℂˣ) :
    ph p a * ((‖(a : ℂ)‖ : ℝ) : ℂ) * chC n (s - 1 / 2) a * ph (2 * p) t =
      chC (n + p) s (t * a) * chC (n - p) s t⁻¹ := by
  rw [← chC_half, chC_add, chC_mul, chC_inv, ← chC_zero_ph]
  have e : chC (n + p) s t * chC (n + p) s a * chC (-(n - p)) (-s) t =
      (chC (n + p) s t * chC (-(n - p)) (-s) t) * chC (n + p) s a := by ring
  rw [e, chC_add, mul_comm]
  congr 2
  · ring
  · ring
  · ring
  · ring
end GlobalTheory.CompanionTheory.GodementFE
