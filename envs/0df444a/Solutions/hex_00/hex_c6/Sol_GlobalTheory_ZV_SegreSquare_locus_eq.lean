-- Prove2me | solution 1 for GlobalTheory.ZV.SegreSquare.locus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:54.247733+00:00
-- url     : https://prove2.me/submissions/bc5b295b-2787-4b1c-bc28-0365ddad5f5f

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
import Theorems.hex_40.hex_3d.Thm_GlobalTheory_ZV_SegreSquare_isUnit_of_mem
import Theorems.hex_8c.hex_f5.Thm_GlobalTheory_ZV_SegreSquare_mem_of_isUnit
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}
variable {M : LB X} {th : σ → M.Sec} {p q : Y ⟶ X} {M₂ : LB Y} {th₂ : σ × σ → M₂.Sec}
variable (hM : M.IsLB) (hM₂ : M₂.IsLB)
  (G : ∀ (y : Y) {j k : M.ι} {l : M₂.ι}, p y ∈ M.U j → q y ∈ M.U k → y ∈ M₂.U l →
    ∃ u : (Y.presheaf.stalk y)ˣ, ∀ i : σ × σ,
      gs p y _ ((th i.1).f j) * gs q y _ ((th i.2).f k) = u * gs (𝟙 Y) y _ ((th₂ i).f l))
include hM hM₂ G
namespace GlobalTheory.ZV.SegreSquare
theorem _root_.solution (i : σ × σ) : Out.nonzeroLocus (th₂ i) =
    p ⁻¹ᵁ Out.nonzeroLocus (th i.1) ⊓ q ⁻¹ᵁ Out.nonzeroLocus (th i.2) := by
  ext y
  obtain ⟨j, hj⟩ := exists_chart hM (p y)
  obtain ⟨k, hk⟩ := exists_chart hM (q y)
  obtain ⟨l, hl⟩ := exists_chart hM₂ y
  obtain ⟨u, hu⟩ := G y hj hk hl
  constructor
  · intro h
    have := u.isUnit.mul (isUnit_of_mem (th₂ i) (𝟙 Y) y h hl)
    rw [← hu] at this
    exact ⟨mem_of_isUnit _ p y hj (isUnit_of_mul_isUnit_left this), mem_of_isUnit _ q y hk (isUnit_of_mul_isUnit_right this)⟩
  · intro h
    have := (isUnit_of_mem (th i.1) p y h.1 hj).mul (isUnit_of_mem (th i.2) q y h.2 hk)
    rw [hu] at this
    exact mem_of_isUnit (th₂ i) (𝟙 Y) y hl (isUnit_of_mul_isUnit_right this)
end GlobalTheory.ZV.SegreSquare
