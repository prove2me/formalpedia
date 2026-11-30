-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceRing.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:09:49.856984+00:00
-- url     : https://prove2.me/submissions/39240c59-aeb9-41a9-9ccd-0977fb002429

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdeal
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_3b.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfIsIntegralLoc
import Theorems.hex_25.hex_c6.Thm_PositivityTheory_Xgn_SequenceRing_exists_emb
import Theorems.hex_11.hex_a9.Thm_PositivityTheory_Xgn_SequenceRing_loc_of_contraction
import Theorems.hex_52.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_chart_point_of_prime
import Theorems.hex_cc.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_regAt_iff_exists_chart_fraction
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
theorem _root_.solution (T : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0)
    (hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c))
    (𝔮 : Ideal (Algebra.adjoin O (Set.range fun j => x j / x c))) (h𝔮 : 𝔮.IsPrime) :
    ∃ q : Cpt ξ, InChart ξ x c q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) ∧
      ∀ a : Ω, a ∈ regAt ξ q ↔ ∃ u v : Algebra.adjoin O (Set.range fun j => x j / x c),
        v ∉ 𝔮 ∧ a * (v : Ω) = (u : Ω) := by
  obtain ⟨emb, hemb⟩ := exists_emb O (Set.range fun j => x j / x c)
  obtain ⟨q, ⟨hq, hI⟩, -⟩ := chart_point_of_prime X Ω ξ ℤ κ x T c hc (𝔮.comap emb) (Ideal.comap_isPrime emb 𝔮)
  exact ⟨q, hq, loc_of_contraction m O _ hA 𝔮 h𝔮 emb hemb (regAt ξ q)
    (fun b hb => (T.ring c hc b).1 hb q hq) hI
    fun a ha => (regAt_iff_exists_chart_fraction X Ω ξ ℤ κ x T c q hq a).1 ha⟩
end PositivityTheory.Xgn.SequenceRing
