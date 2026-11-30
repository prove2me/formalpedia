-- Prove2me | Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:50:51.348959+00:00
-- url     : https://prove2.me/theorems/b2e83324-3be2-5d81-a990-e8682dfb8d2b
-- title:
--   Kills Over Of Square Zero Ideal
-- statement:
--   Definitions and structural lemmas for Kills Over Of Square Zero Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/KillsOverOfSquareZeroIdeal.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Theorems.hex_c0.hex_03.Thm_CoverDenseAlt_spMap_spMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
namespace CoverDenseAlt
section
variable {S : Scheme.{0}} {B : Type} [CommRing B] {b : Sp B ⟶ S} {A A' : Type} [CommRing A] [CommRing A']
  {g : B →+* A} {g' : B →+* A'}
noncomputable def tm (b : Sp B ⟶ S) (φ : A →+* A') (h : φ.comp g = g') :
    Over.mk (spMap g' ≫ b) ⟶ Over.mk (spMap g ≫ b) :=
  Over.homMk (spMap φ) (by
    change spMap φ ≫ spMap g ≫ b = spMap g' ≫ b
    rw [← Category.assoc, spMap_spMap, h])
theorem charVal_tm {X : Type} [AddCommGroup X] (φ : A →+* A') (h : φ.comp g = g')
    (t : Over.mk (spMap g ≫ b) ⟶ splitTorus S X) (χ : X) : charVal (tm b φ h ≫ t) χ = φ (charVal t χ) :=
  TorusModel.charVal_comp φ t _ rfl χ
theorem one_left_lemma_3 {S : Scheme.{0}} {G : Over S} [GrpObj G] {P Q : Over S} (f : P ⟶ Q) :
    (1 : P ⟶ G).left = f.left ≫ (1 : Q ⟶ G).left := by
  have : f ≫ (1 : Q ⟶ G) = 1 := by
    rw [Hom.one_def, Hom.one_def, ← Category.assoc, toUnit_unique (f ≫ toUnit Q) (toUnit P)]
  rw [← this]
  rfl
theorem charVal_congr_left {S : Scheme.{0}} {X : Type} [AddCommGroup X] {A : Type} [CommRing A]
    {a a' : Sp A ⟶ S} (t : Over.mk a ⟶ splitTorus S X) (t' : Over.mk a' ⟶ splitTorus S X)
    (h : t.left = t'.left) (χ : X) : charVal t χ = charVal t' χ := by
  unfold charVal
  rw [h]
theorem red {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {u : splitTorus S X ⟶ G} {Y : AddSubgroup X}
    {I : Ideal B} (hk : KillsOver u Y (spMap (Ideal.Quotient.mk I) ≫ b))
    (t : Over.mk (spMap g ≫ b) ⟶ splitTorus S X) (ht : ∀ y ∈ Y, charVal t y = 1) :
    spMap (Ideal.Quotient.mk (I.map g)) ≫ (t ≫ u).left =
      spMap (Ideal.Quotient.mk (I.map g)) ≫ (1 : Over.mk (spMap g ≫ b) ⟶ G).left := by
  let J := I.map g
  let g0 : B ⧸ I →+* A ⧸ J := Ideal.quotientMap J g Ideal.le_comap_map
  have hg0 : g0.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp g := Ideal.quotientMap_comp_mk _
  have w : spMap (Ideal.Quotient.mk J) ≫ spMap g ≫ b = spMap g0 ≫ spMap (Ideal.Quotient.mk I) ≫ b := by
    rw [← Category.assoc, ← Category.assoc, spMap_spMap, spMap_spMap, hg0]
  let f : Over.mk (spMap g0 ≫ spMap (Ideal.Quotient.mk I) ≫ b) ⟶ Over.mk (spMap g ≫ b) :=
    Over.homMk (spMap (Ideal.Quotient.mk J)) w
  have hc : ∀ y ∈ Y, charVal (f ≫ t) y = 1 := by
    intro y hy
    have e0 : (f ≫ t).left = (tm b (Ideal.Quotient.mk J) (rfl : (Ideal.Quotient.mk J).comp g = _) ≫ t).left := by
      simp only [Over.comp_left, f, tm, Over.homMk_left]
    have e1 := charVal_congr_left _ _ e0 y
    have e2 := charVal_tm (b := b) (Ideal.Quotient.mk J) (rfl : (Ideal.Quotient.mk J).comp g = _) t y
    rw [e1, e2, ht y hy, map_one]
  have h2 := hk _ g0 (f ≫ t) hc
  have hl : ((f ≫ t) ≫ u).left = (1 : Over.mk (spMap g0 ≫ spMap (Ideal.Quotient.mk I) ≫ b) ⟶ G).left := by
    rw [h2]
  rw [one_left_lemma_3 f] at hl
  simp only [f, Over.comp_left, Over.homMk_left, Category.assoc] at hl
  exact hl
theorem sq_map {I : Ideal B} (hI : I ^ 2 = ⊥) (g : B →+* A) : (I.map g) ^ 2 = ⊥ := by
  rw [← Ideal.map_pow, hI, Ideal.map_bot]
theorem isGrpPullback_one_left {S : Scheme.{0}} {B : Type} [CommRing B] {b : Sp B ⟶ S} {A : Type} [CommRing A]
    {G : Over S} [GrpObj G] (g : B →+* A) :
    (1 : Over.mk (spMap g ≫ b) ⟶ G).left = spMap g ≫ (1 : Over.mk b ⟶ G).left := by
  have : (Over.homMk (spMap g) rfl : Over.mk (spMap g ≫ b) ⟶ Over.mk b) ≫ (1 : Over.mk b ⟶ G) = 1 := by
    rw [Hom.one_def, Hom.one_def, ← Category.assoc]
    congr 1
  rw [← this]
  rfl
theorem one_in {G : Over S} [GrpObj G] {W : G.left.Opens} (ho : ⊤ ≤ (1 : Over.mk b ⟶ G).left ⁻¹ᵁ W)
    (g : B →+* A) : ⊤ ≤ (1 : Over.mk (spMap g ≫ b) ⟶ G).left ⁻¹ᵁ W := by
  rw [isGrpPullback_one_left]
  have hW : (1 : Over.mk b ⟶ G).left ⁻¹ᵁ W = ⊤ := top_le_iff.mp ho
  rw [Scheme.Hom.comp_preimage, hW]
  simp
variable {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {u : splitTorus S X ⟶ G} {Y : AddSubgroup X}
  {I : Ideal B}
theorem pt_in (hI : I ^ 2 = ⊥) (hk : KillsOver u Y (spMap (Ideal.Quotient.mk I) ≫ b)) {W : G.left.Opens}
    (ho : ⊤ ≤ (1 : Over.mk b ⟶ G).left ⁻¹ᵁ W) (t : Over.mk (spMap g ≫ b) ⟶ splitTorus S X)
    (ht : ∀ y ∈ Y, charVal t y = 1) : ⊤ ≤ (t ≫ u).left ⁻¹ᵁ W := by
  have hJ : (I.map g) ^ 2 = ⊥ := sq_map hI g
  have hle : I.map g ≤ nilradical A := by
    intro x hx
    refine ⟨2, ?_⟩
    have h2 := Ideal.pow_mem_pow hx 2
    rw [hJ] at h2
    simpa using h2
  have hsurj := (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hle).2
  have e := red hk t ht
  have h1 : ⊤ ≤ (1 : Over.mk (spMap g ≫ b) ⟶ G).left ⁻¹ᵁ W := one_in ho g
  intro x _
  obtain ⟨y, hy⟩ := hsurj x
  have hy' : y ∈ (spMap (Ideal.Quotient.mk (I.map g)) ≫ (t ≫ u).left) ⁻¹ᵁ W := by
    rw [e, Scheme.Hom.comp_preimage, top_le_iff.mp h1]
    simp
    trivial
  rw [← hy]
  exact hy'
end
end CoverDenseAlt


