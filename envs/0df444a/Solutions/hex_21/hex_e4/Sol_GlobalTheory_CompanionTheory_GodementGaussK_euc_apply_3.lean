-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GodementGaussK.euc_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:21.627542+00:00
-- url     : https://prove2.me/submissions/5cd88710-0af1-41c4-a3e8-d90cdb7f23d5

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_fe.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementGaussK
theorem solution (p : M23 × (Fin 2 → ℂ)) : euc p = toEuc p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold euc; try unfold toEuc; first | rfl | simp_all | ring | omega | grind | aesop)
