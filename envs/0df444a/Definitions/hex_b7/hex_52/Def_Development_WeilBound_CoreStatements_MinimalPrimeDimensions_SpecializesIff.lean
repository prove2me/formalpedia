-- Prove2me | Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:37:36.516195+00:00
-- url     : https://prove2.me/theorems/b7529a1a-1c96-558d-952d-739968fa5e20
-- title:
--   Specializes Iff
-- statement:
--   Definitions and structural lemmas for Specializes Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
namespace ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
abbrev qOf {U : Z.Opens} (hU : IsAffineOpen U) {z : Z} (hz : z ∈ U) : Ideal Γ(Z, U) :=
  (hU.primeIdealOf ⟨z, hz⟩).asIdeal
structure Ch (p : Z ⟶ Sp R) (s : Fin m → B.Sec) (k : Fin m) (t : Fin m → Γ(Z, nonzeroLocus (s k))) : Prop where
  aff : IsAffineOpen (nonzeroLocus (s k))
  surj : Function.Surjective (eval₂Hom (algX p (nonzeroLocus (s k))) t)
  rel : ∀ j i, resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s j).f i) =
      resG Z (inf_le_left : nonzeroLocus (s k) ⊓ B.U i ≤ nonzeroLocus (s k)) (t j) *
        resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s k).f i)
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
theorem Ch.germ (h : Ch p s k t) {z : Z} (hz : z ∈ nonzeroLocus (s k)) {i : B.ι} (hi : z ∈ B.U i) (j : Fin m) :
    (Z.presheaf.germ _ z hi).hom ((s j).f i) =
      (Z.presheaf.germ _ z hz).hom (t j) * (Z.presheaf.germ _ z hi).hom ((s k).f i) := by
  have hzi : z ∈ nonzeroLocus (s k) ⊓ B.U i := ⟨hz, hi⟩
  have hc := congrArg (Z.presheaf.germ _ z hzi).hom (h.rel j i)
  rw [map_mul] at hc
  erw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply] at hc
  exact hc
variable [IsIntegral Z]
end ChowFormHeightComparison₂.CF.P
namespace ChowFormHeightComparison₂.CF
end ChowFormHeightComparison₂.CF


