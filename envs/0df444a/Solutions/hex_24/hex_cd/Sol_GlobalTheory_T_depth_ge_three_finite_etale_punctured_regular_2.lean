-- Prove2me | solution 2 for GlobalTheory.T.depth_ge_three_finite_etale_punctured_regular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:38:12.206248+00:00
-- url     : https://prove2.me/submissions/79fc73cf-b0e6-49cc-b3dd-f0340808b408

import Mathlib
import Definitions.hex_47.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthGeThreeFiniteEtalePuncturedRegular
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthGeThreeFiniteEtalePuncturedRegularStatement
import Theorems.hex_99.hex_5a.Thm_GlobalTheory_LocalLefschetz_depth_three
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsAdicComplete (maximalIdeal R) R → 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ∉ maximalIdeal R ^ 2 → ∀ [IsLocalRing (R ⧸ Ideal.span {f})], GlobalTheory.PurityFree (R ⧸ Ideal.span {f}) → ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A], ReciprocityTheory.CA.ModDepthGE R A 2 → (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ReciprocityTheory.CA.ModDepthGE R A 3 := by
  first
  | exact (fun R CommRing R IsRegularLocalRing R => (fun hh1 => (fun hh2 => (((GlobalTheory.LocalLefschetz.depth_three R CommRing R _ R) hh1) hh2))))
  | (intros; exact (fun R CommRing R IsRegularLocalRing R => (fun hh1 => (fun hh2 => (((GlobalTheory.LocalLefschetz.depth_three R CommRing R _ R) hh1) hh2)))))
  | (apply GlobalTheory.LocalLefschetz.depth_three <;> first | assumption | infer_instance)
