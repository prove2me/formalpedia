-- Prove2me | Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:54:08.92114+00:00
-- url     : https://prove2.me/theorems/a714368c-5f8e-4002-976c-9aeb272015d1
-- title:
--   Is Strictly Semistable Model
-- statement:
--   Definitions and structural lemmas for Is Strictly Semistable Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistableModel.lean

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_95.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubsingletonObjOfIsEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace GlobalTheory.Et
section Transfer
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
end Transfer
section Semistable
variable (O : Type) [CommRing O] (ϖ : O) (m r : ℕ)
abbrev ssModel : Type :=
  MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) -
      MvPolynomial.C ϖ}
theorem isStrictlySemistable_model (h1 : 1 ≤ r) (h2 : r ≤ m) :
    IsStrictlySemistable ϖ (Spec.map (CommRingCat.ofHom (algebraMap O (ssModel O ϖ m r)))) := by
  intro x
  refine ⟨⊤, isAffineOpen_top _, trivial, m, r, h1, h2, (Scheme.ΓSpecIso (CommRingCat.of (ssModel O ϖ m r))).inv.hom,
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso _), ?_⟩
  have h : (Spec.map (CommRingCat.ofHom (algebraMap O (ssModel O ϖ m r)))).appTop =
      (Spec.map (CommRingCat.ofHom (algebraMap O (ssModel O ϖ m r)))).appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE _
  rw [← h, ← Scheme.ΓSpecIso_inv_naturality]
  rfl
example : IsStrictlySemistable (2 : ℤ) (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ssModel ℤ 2 2 2)))) :=
  isStrictlySemistable_model ℤ 2 2 2 (by norm_num) le_rfl
end Semistable
section MuTest
example : (-1 : ℤˣ) ∈ rootsOfUnity 2 ℤ := by
  rw [mem_rootsOfUnity]; decide
end MuTest
end GlobalTheory.Et
end


