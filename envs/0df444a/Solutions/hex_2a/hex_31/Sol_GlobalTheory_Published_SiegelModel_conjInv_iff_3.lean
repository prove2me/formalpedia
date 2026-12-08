-- Prove2me | solution 3 for GlobalTheory.Published.SiegelModel.conjInv_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:33.273551+00:00
-- url     : https://prove2.me/submissions/79fc2a7d-36d9-46e9-8bc1-08fc6a139058

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
omit [NumberField K]
theorem solution (h : HermFam K (Fin m → K)) : ConjInv h ↔ h.IsConjInv := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ConjInv; try unfold h.IsConjInv; first | tauto | simp_all | grind | aesop)
