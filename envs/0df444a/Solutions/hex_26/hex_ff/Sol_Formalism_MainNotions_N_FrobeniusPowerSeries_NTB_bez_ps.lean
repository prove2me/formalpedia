-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NTB.bez_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:17.606882+00:00
-- url     : https://prove2.me/submissions/94c32168-439c-43f2-ba2b-4a4656b181f5

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_0f.hex_55.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_ps_eq
import Theorems.hex_61.hex_8b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_bez_pow
import Theorems.hex_49.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps_mem
import Theorems.hex_ea.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_ps_mem__ea8afa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (hR : GS.RD W) {s t : ℕ} (hst : s ≠ t) (a b : ℕ) :
    ∃ K, ∃ α ∈ W.AΔ, ∃ β ∈ W.AΔ, α * ps W s ^ a + β * ps W t ^ b = lA W ^ K := by
  rcases lt_or_gt_of_ne hst with h | h
  · obtain ⟨g, hg, he⟩ := ps_eq hR h
    have he' : lA W = ps W t + ps W s * (-g) := by rw [he]; ring
    obtain ⟨α, hα, β, hβ, e⟩ := bez_pow (GS.ps_mem W t) (GS.ps_mem W s) (neg_mem hg) he' b a
    exact ⟨b * a, β, hβ, α, hα, by rw [← e]; ring⟩
  · obtain ⟨g, hg, he⟩ := ps_eq hR h
    have he' : lA W = ps W s + ps W t * (-g) := by rw [he]; ring
    obtain ⟨α, hα, β, hβ, e⟩ := bez_pow (GS.ps_mem W s) (GS.ps_mem W t) (neg_mem hg) he' a b
    exact ⟨a * b, α, hα, β, hβ, e⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
