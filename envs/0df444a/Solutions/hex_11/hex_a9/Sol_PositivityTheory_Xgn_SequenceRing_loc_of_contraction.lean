-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceRing.loc_of_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:51:04.812199+00:00
-- url     : https://prove2.me/submissions/6d99a478-4e9f-4b20-9c75-b213bc7cdfd7

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdeal
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_3b.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfIsIntegralLoc
import Theorems.hex_6e.hex_15.Thm_PositivityTheory_Xgn_SequenceRing_exists_den
import Theorems.hex_54.hex_7d.Thm_PositivityTheory_Xgn_SequenceRing_isUnit_den
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceRing
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  (O : Type) [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
include m
namespace PositivityTheory.Xgn.SequenceRing
theorem _root_.solution (s : Set Ω) (hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin ℤ s)
    (𝔮 : Ideal (Algebra.adjoin O s)) (h𝔮 : 𝔮.IsPrime) (emb : Algebra.adjoin ℤ s →+* Algebra.adjoin O s)
    (hemb : ∀ b, (emb b : Ω) = b) (R : Subring Ω) (hB : ∀ b ∈ Algebra.adjoin ℤ s, b ∈ R)
    (hI : ∀ b : Algebra.adjoin ℤ s, emb b ∉ 𝔮 ↔ ((b : Ω) ≠ 0 ∧ (b : Ω) ∈ R ∧ (b : Ω)⁻¹ ∈ R))
    (hR : ∀ a ∈ R, ∃ t ∈ Algebra.adjoin ℤ s, (t ≠ 0 ∧ t ∈ R ∧ t⁻¹ ∈ R) ∧ t * a ∈ Algebra.adjoin ℤ s) :
    (∀ o : O, algebraMap O Ω o ∈ R) ∧ ∀ a : Ω, a ∈ R ↔ ∃ u v : Algebra.adjoin O s, v ∉ 𝔮 ∧ a * (v : Ω) = (u : Ω) := by
  have hd𝔮 : ∀ d : A, d ∉ m → emb ⟨_, hA d⟩ ∉ 𝔮 := fun d hd h =>
    h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_den m O _ hd _ (hemb _)))
  have hC : ∀ z ∈ Algebra.adjoin O s, z ∈ R := fun z hz => by
    obtain ⟨d, hd, hz⟩ := exists_den m O _ hA _ Algebra.subset_adjoin hz
    obtain ⟨h0, -, hi⟩ := (hI ⟨_, hA d⟩).1 (hd𝔮 d hd)
    rw [← inv_mul_cancel_left₀ h0 z]
    exact mul_mem hi (hB _ hz)
  refine ⟨fun o => hC _ ((Algebra.adjoin O s).algebraMap_mem o), fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨t, ht, hu, hta⟩ := hR a ha
    refine ⟨emb ⟨_, hta⟩, emb ⟨t, ht⟩, (hI ⟨t, ht⟩).2 hu, ?_⟩
    rw [hemb, hemb]
    exact mul_comm a t
  · rintro ⟨u, v, hv, e⟩
    obtain ⟨d, hd, hz⟩ := exists_den m O _ hA _ Algebra.subset_adjoin v.2
    have he : emb ⟨_, hz⟩ = emb ⟨_, hA d⟩ * v := Subtype.ext (by rw [Subalgebra.coe_mul, hemb, hemb])
    have hne : emb ⟨_, hz⟩ ∉ 𝔮 := fun h => by
      rw [he] at h
      rcases h𝔮.mem_or_mem h with h1 | h1
      · exact hd𝔮 d hd h1
      · exact hv h1
    obtain ⟨h0, -, hi⟩ := (hI ⟨_, hz⟩).1 hne
    replace h0 : algebraMap A Ω d * (v : Ω) ≠ 0 := h0
    replace hi : (algebraMap A Ω d * (v : Ω))⁻¹ ∈ R := hi
    have : a = (algebraMap A Ω d * u) * (algebraMap A Ω d * v)⁻¹ := by
      rw [← e, eq_mul_inv_iff_mul_eq₀ h0]; ring
    rw [this]
    exact mul_mem (mul_mem (hB _ (hA d)) (hC _ u.2)) hi
end PositivityTheory.Xgn.SequenceRing
