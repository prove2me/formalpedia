-- Prove2me | solution 1 for GlobalTheory.T.vector_bundle_surface_nonzero_line_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:53:24.660613+00:00
-- url     : https://prove2.me/submissions/337634f7-500c-477f-916b-97b017bd4fc3

import Mathlib
import Definitions.hex_b7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSurfaceNonzeroLineQuotient
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSurfaceNonzeroLineQuotientStatement
import Theorems.hex_7b.hex_d9.Thm_GlobalTheory_Proof_Div_vector_bundle_surface_nonzero_line_quotient_exists_hom_isVB_one_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T], IsProjSurface k T → ∀ (E : T.Modules) (r : ℕ), IsVB E (r + 1) → ∃ (L : T.Modules) (φ : E ⟶ L), IsVB L 1 ∧ φ ≠ 0 := by
  first | exact @GlobalTheory.Proof.Div.vector_bundle_surface_nonzero_line_quotient.exists_hom_isVB_one_ne_zero | exact GlobalTheory.Proof.Div.vector_bundle_surface_nonzero_line_quotient.exists_hom_isVB_one_ne_zero | (intros; apply GlobalTheory.Proof.Div.vector_bundle_surface_nonzero_line_quotient.exists_hom_isVB_one_ne_zero <;> assumption)
end _root_.GlobalTheory.T
