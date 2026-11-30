-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieVB.exists_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:56:58.892957+00:00
-- url     : https://prove2.me/submissions/a0a62aba-c5bd-4f11-9e4e-186f1c9e8e9d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_91.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAtStatement
import Definitions.hex_e2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueLatOfChartBundle
import Theorems.hex_bf.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_TieVB_exists_point
import Theorems.hex_27.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_TieVB_exists_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieVB
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.TieVB
theorem _root_.solution (hT : CoordTie o ξ x) {c : κ} (hc : x c ≠ 0) {f a : Ω} (hf : f ∈ chartRing o x c)
    (h : ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p f → a ∈ regAt ξ p) :
    ∃ n : ℕ, f ^ n * a ∈ chartRing o x c := by
  let I : Ideal (chartRing o x c) :=
    { carrier := {s | (s : Ω) * a ∈ chartRing o x c}
      add_mem' := fun {u v} hu hv => by
        show ((u + v : chartRing o x c) : Ω) * a ∈ chartRing o x c
        have : ((u + v : chartRing o x c) : Ω) * a = (u : Ω) * a + (v : Ω) * a := by
          push_cast; ring
        rw [this]
        exact add_mem hu hv
      zero_mem' := by
        show ((0 : chartRing o x c) : Ω) * a ∈ chartRing o x c
        simp
      smul_mem' := fun t u hu => by
        show ((t • u : chartRing o x c) : Ω) * a ∈ chartRing o x c
        have : ((t • u : chartRing o x c) : Ω) * a = (t : Ω) * ((u : Ω) * a) := by
          simp [_root_.mul_assoc]
        rw [this]
        exact mul_mem t.2 hu }
  have hrad : (⟨f, hf⟩ : chartRing o x c) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hle, hP⟩
    by_contra hfP
    obtain ⟨p, hp, hs⟩ := exists_point hT hc P hP
    have hu : unitAt ξ p f := by
      by_contra hn
      exact hfP ((hs ⟨f, hf⟩).2 hn)
    obtain ⟨s, hsA, hsu, hsa⟩ := exists_den hT hp (h p hp hu)
    exact (hs ⟨s, hsA⟩).1 (hle hsa) hsu
  obtain ⟨n, hn⟩ := hrad
  exact ⟨n, hn⟩
end GlobalTheory.CompanionTheory.Ar.TieVB
