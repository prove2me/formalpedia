-- Prove2me | Definitions.hex_4b.hex_7b.Def_Development_AutomorphicArithmetic_WhittakerHecke_CechCocycleLineBundle
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_CechCocycleLineBundle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T23:45:30.223661+00:00
-- url     : https://prove2.me/theorems/4b7b0bf5-fa32-5240-93b8-d6a31ade56d1
-- title:
--   Cech Cocycle Line Bundle
-- statement:
--   Definitions and structural lemmas for Cech Cocycle Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/CechCocycleLineBundle.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_d2.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherBis
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_92.hex_93.Thm_P2M_UpperTheory_Reformulated_B_Qk57_eval__scale__47e91675d53f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable def rho {R : Type} [CommRing R] {W : Scheme.{0}} (s : W ⟶ Sp R) :
    R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop).hom
section
variable {R : Type} [CommRing R] {W : Scheme.{0}} (s : W ⟶ Sp R) {M : ℕ}
noncomputable def phi (U : W.Opens) (x : Fin (M + 1) → Γ(W, U)) :
    MvPolynomial (Fin (M + 1)) R →+* Γ(U, ⊤) :=
  eval₂Hom (U.ι.appTop.hom.comp (rho s)) fun l => U.topIso.inv (x l)
lemma phi_X (U : W.Opens) (x : Fin (M + 1) → Γ(W, U)) (l : Fin (M + 1)) :
    phi s U x (X l) = U.topIso.inv (x l) := by
  simp [phi]
lemma phi_irr (U : W.Opens) (x : Fin (M + 1) → Γ(W, U)) (m : Fin (M + 1)) (hx : x m = 1) :
    (HomogeneousIdeal.irrelevant (grading R M)).toIdeal.map (phi s U x) = ⊤ :=
  map_irrelevant_eq_top _ m (by rw [phi_X, hx, map_one]; exact isUnit_one)
noncomputable def loc (U : W.Opens) (x : Fin (M + 1) → Γ(W, U)) (m : Fin (M + 1))
    (hx : x m = 1) : U.toScheme ⟶ PSpace R M :=
  Proj.fromOfGlobalSections (grading R M) (phi s U x) (phi_irr s U x m hx)
end
section
variable {R : Type} [CommRing R] {W : Scheme.{0}} (s : W ⟶ Sp R) {M : ℕ}
end


