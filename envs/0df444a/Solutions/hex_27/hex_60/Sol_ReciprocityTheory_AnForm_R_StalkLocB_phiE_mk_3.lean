-- Prove2me | solution 3 for ReciprocityTheory.AnForm.R.StalkLocB.phiE_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:57:00.005857+00:00
-- url     : https://prove2.me/submissions/52019e3f-caf9-4b94-8d22-0b3ee4e60941

import Mathlib
import Definitions.hex_1b.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChart
import Definitions.hex_21.hex_6e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
noncomputable section
open ReciprocityTheory.AnForm.R.StalkLocB
variable {W : Scheme.{0}} (V : W.Opens) {n : ℕ} (K : Ideal (MvPolynomial (Fin n) ℂ))
  (iso : V.toScheme ≅ Spec (.of (MvPolynomial (Fin n) ℂ ⧸ K)))
theorem solution (f : MvPolynomial (Fin n) ℂ) :
    phiE V K iso (Ideal.Quotient.mk K f) = secH V K iso f := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold phiE; try unfold iso; try unfold Ideal.Quotient.mk; first | rfl | omega | ring | norm_num | simp_all | grind)
