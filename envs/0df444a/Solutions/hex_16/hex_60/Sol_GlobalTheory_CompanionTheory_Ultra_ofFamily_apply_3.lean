-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ultra.ofFamily_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:19.527251+00:00
-- url     : https://prove2.me/submissions/e1532e2a-d767-4580-b0c7-7bc60f48f02a

import Mathlib
import Definitions.hex_6a.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteAffineCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ultra
variable {ι : Type} (U : Ultrafilter ι)
variable {A : ι → Type} [∀ i, CommRing (A i)] {B : Type} [CommRing B]
theorem solution (h : ∀ i, B → A i) (h1 hadd hmul) (b : B) :
    ofFamily U h h1 hadd hmul b = mk U (fun i => h i b) := by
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
  | (try unfold ofFamily; first | rfl | simp_all | ring | omega | grind | aesop)
