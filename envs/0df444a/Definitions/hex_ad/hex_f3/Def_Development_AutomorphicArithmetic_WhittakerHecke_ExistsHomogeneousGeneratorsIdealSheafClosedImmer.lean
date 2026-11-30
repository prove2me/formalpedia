-- Prove2me | Definitions.hex_ad.hex_f3.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsHomogeneousGeneratorsIdealSheafClosedImmer
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsHomogeneousGeneratorsIdealSheafClosedImmer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:04:49.055824+00:00
-- url     : https://prove2.me/theorems/adf37dd9-97ec-5ad1-bcca-86ade8624e19
-- title:
--   Exists Homogeneous Generators Ideal Sheaf Closed Immer
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Generators Ideal Sheaf Closed Immer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsHomogeneousGeneratorsIdealSheafClosedImmer.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace UpperTheory.HomogeneousExtension
variable {R : Type} [CommRing R] {N : ℕ} {Z : Scheme.{0}} (i : Z ⟶ PSpace R N)
noncomputable def phi (a : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) R →+* Γ(Z, i ⁻¹ᵁ Proj.basicOpen (grading R N) (X a)) :=
  (i.appLE _ _ le_rfl).hom.comp (chartHom a)
lemma isAffineOpen_U [IsClosedImmersion i] (a : Fin (N + 1)) :
    IsAffineOpen (i ⁻¹ᵁ Proj.basicOpen (grading R N) (X a)) := by
  have h : IsAffineOpen (Proj.basicOpen (grading R N) (X a)) :=
    Proj.isAffineOpen_basicOpen (grading R N) (X a) (X_mem a) one_pos
  exact h.preimage i
end UpperTheory.HomogeneousExtension


