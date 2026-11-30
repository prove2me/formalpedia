-- Prove2me | Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:41:22.203775+00:00
-- url     : https://prove2.me/theorems/716d6d5f-4b91-5a14-9ed3-8e511b5dc861
-- title:
--   Exists Charts Square Zero Presented Scheme
-- statement:
--   Definitions and structural lemmas for Exists Charts Square Zero Presented Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartsSquareZeroPresentedScheme.lean

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
def chartOpen (P : S.Presents s i) (T : AffOp X₀) : X.Opens :=
  haveI := P.isOpen T
  (P.y T).opensRange
theorem preimage_chartOpen (P : S.Presents s i) (T : AffOp X₀) : P.y T ⁻¹ᵁ chartOpen P T = ⊤ := by
  haveI := P.isOpen T
  exact Scheme.Hom.preimage_opensRange _
def chartSec (P : S.Presents s i) (T : AffOp X₀) : Γ(X, chartOpen P T) ⟶ CommRingCat.of (S.F.obj T) :=
  (P.y T).appLE (chartOpen P T) ⊤ (preimage_chartOpen P T).ge ≫ (Scheme.ΓSpecIso _).hom
instance isIso_chartSec (P : S.Presents s i) (T : AffOp X₀) : IsIso (chartSec P T) := by
  haveI := P.isOpen T
  haveI : IsIso ((P.y T).app (chartOpen P T)) := Scheme.Hom.isIso_app _ _ le_rfl
  have h : homOfLE (preimage_chartOpen P T).ge = eqToHom (preimage_chartOpen P T).symm :=
    Subsingleton.elim _ _
  unfold chartSec Scheme.Hom.appLE
  rw [h]
  infer_instance
theorem chartOpen_le (P : S.Presents s i) ⦃T T' : AffOp X₀⦄ (a : T ⟶ T') : chartOpen P T' ≤ chartOpen P T := by
  haveI := P.isOpen T
  haveI := P.isOpen T'
  intro x hx
  change x ∈ ((P.y T').opensRange : Set X) at hx
  change x ∈ ((P.y T).opensRange : Set X)
  rw [Scheme.Hom.coe_opensRange] at hx ⊢
  obtain ⟨q, rfl⟩ := hx
  rw [← P.nat a, Scheme.Hom.comp_apply]
  exact Set.mem_range_self _
def chartInv (P : S.Presents s i) (T : AffOp X₀) : S.F.obj T →+* Γ(X, chartOpen P T) :=
  (RingEquiv.ofBijective (chartSec P T).hom (ConcreteCategory.bijective_of_isIso (chartSec P T))).symm.toRingHom
end GlobalTheory.PresCharts


