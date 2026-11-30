-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis__481601ef23ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:26.23634+00:00
-- url     : https://prove2.me/submissions/46e388ac-7af7-4740-ad41-c257a9f26c56

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Theorems.hex_e8.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_locBasis
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ℓ : ℕ) (hℓ : ℓ.Prime)
include hℓ
namespace GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
theorem _root_.solution [IsDedekindDomain R] [Module.Finite ℤ R] {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : ∃ b : Fin (Module.finrank R M) → M, IsLocBasis R ℓ b := by
  obtain ⟨g, b, hli, n, hn, hsp⟩ := locBasis R ℓ hℓ (M := M)
  have hn0 : (n : R) ≠ 0 := by
    have : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero ℓ)
    exact_mod_cast this
  have hmem : ∀ y : M, (n : R) • y ∈ Submodule.span R (Set.range b) := by
    intro y
    rw [Nat.cast_smul_eq_nsmul]
    exact hsp y
  have h1 : Module.finrank R (Submodule.span R (Set.range b)) = g := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 := Submodule.finrank_le (Submodule.span R (Set.range b))
  have hinj : Function.Injective ((n : R) • LinearMap.id : M →ₗ[R] M) := by
    intro x y hxy
    exact smul_right_injective M hn0 hxy
  have h3 := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (Submodule.span R (Set.range b)) ((n : R) • LinearMap.id) hmem)
    (by
      intro x y hxy
      apply hinj
      simpa using congrArg Subtype.val hxy)
  have hg : g = Module.finrank R M := by omega
  subst hg
  exact ⟨b, hli, n, hn, hsp⟩
end GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
