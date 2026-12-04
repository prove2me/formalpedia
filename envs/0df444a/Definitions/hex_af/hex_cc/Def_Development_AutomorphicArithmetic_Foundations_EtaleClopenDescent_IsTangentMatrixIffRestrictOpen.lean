-- Prove2me | Definitions.hex_af.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsTangentMatrixIffRestrictOpen
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsTangentMatrixIffRestrictOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:45:46.153846+00:00
-- url     : https://prove2.me/theorems/afccc946-22e3-5995-a345-56d6a72c6c55
-- title:
--   Is Tangent Matrix Iff Restrict Open
-- statement:
--   Definitions and structural lemmas for Is Tangent Matrix Iff Restrict Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/IsTangentMatrixIffRestrictOpen.lean

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id


set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
noncomputable section
namespace UpperTheory.TanRes
def Wit {B : Type} [CommRing B] [Algebra ℂ B] (d : ℕ) (ev : B → ℂ) (τ₁ τ₂ : Fin d → B)
    (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ φ : Ω[B⁄ℂ] →ₗ[ℂ] (Fin d → ℂ),
    (∀ (b : B) (ω : Ω[B⁄ℂ]), φ (b • ω) = ev b • φ ω) ∧
    (∀ l, φ (D ℂ B (τ₁ l)) = Pi.single l 1) ∧
    (∀ j, φ (D ℂ B (τ₂ j)) = fun l => A j l) ∧
    ∀ ω : Ω[B⁄ℂ], φ ω = 0 → ∃ (m : ℕ) (b : Fin m → B) (ω' : Fin m → Ω[B⁄ℂ]),
      (∀ i, ev (b i) = 0) ∧ ω = ∑ i, b i • ω' i
section Geo
variable {Z Y : Scheme.{0}} {s : Z ⟶ Sp ℂ} {s' : Y ⟶ Sp ℂ}
def evS (y : CxPts s' (RingHom.id ℂ)) {V : Y.Opens} (h : y ∈ CxPts.ptsIn s' (RingHom.id ℂ) V) : Sec s' V →+* ℂ :=
  CxPts.evHom h
theorem image_preimage_ι {X : Scheme.{0}} (O : X.Opens) {U : X.Opens} (h : U ≤ O) : O.ι ''ᵁ O.ι ⁻¹ᵁ U = U := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.2 h
theorem isIso_ι_app {X : Scheme.{0}} (O : X.Opens) {U : X.Opens} (h : U ≤ O) : IsIso (O.ι.app U) := by
  rw [Scheme.Opens.ι_app]
  have key : ∀ {A B : X.Opens} (f : A ⟶ B), A = B → IsIso (X.presheaf.map f.op) := by
    rintro A B f rfl
    rw [Subsingleton.elim f (𝟙 A), op_id, CategoryTheory.Functor.map_id]
    infer_instance
  exact key _ (image_preimage_ι O h)
def appAlg {X : Scheme.{0}} (p : X ⟶ Sp ℂ) (O : X.Opens) {U : X.Opens} (h : U ≤ O) :
    Sec p U ≃ₐ[ℂ] Sec (O.ι ≫ p) (O.ι ⁻¹ᵁ U) :=
  AlgEquiv.ofBijective
    { appSec p (O.ι ≫ p) O.ι U with
      commutes' := fun r => (semiHom_appSec (rfl : O.ι ≫ p = O.ι ≫ p) U).map_algebraMap r }
    (haveI := isIso_ι_app O h
     ConcreteCategory.bijective_of_isIso (O.ι.app U))
end Geo
end UpperTheory.TanRes


