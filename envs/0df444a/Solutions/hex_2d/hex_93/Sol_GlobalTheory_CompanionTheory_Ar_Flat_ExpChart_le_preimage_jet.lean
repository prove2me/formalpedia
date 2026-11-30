-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.le_preimage_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:15:33.788793+00:00
-- url     : https://prove2.me/submissions/406862b4-dc7e-4013-a738-4388ff3bc142

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Theorems.hex_ad.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_aug_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
open GlobalTheory.HolHom
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
theorem _root_.solution {X : Scheme.{0}} {ξ : Sp (J1 g) ⟶ X} {x : Sp ℂ ⟶ X}
    (h : spMap (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ) ≫ ξ = x) {U : X.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U) : ⊤ ≤ ξ ⁻¹ᵁ U := by
  subst h
  intro p _
  let ρ : J1 g →+* ℂ := (Chart.jetAug ℂ (Fin g) 1 : J1 g →+* ℂ)
  have hsurj : Function.Surjective ρ := fun r => ⟨algebraMap ℂ _ r, (Chart.jetAug ℂ (Fin g) 1).commutes r⟩
  have hmax : (RingHom.ker ρ).IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hsurj
  have hle : RingHom.ker ρ ≤ p.asIdeal := fun a ha =>
    p.isPrime.mem_of_pow_mem 2 (by rw [aug_sq ha]; exact zero_mem _)
  have hp : RingHom.ker ρ = p.asIdeal := hmax.eq_of_le p.isPrime.ne_top hle
  let q : Sp ℂ := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  have e : spMap ρ q = p := by
    apply PrimeSpectrum.ext
    show Ideal.comap ρ ⊥ = p.asIdeal
    rw [← hp]
    rfl
  have := hx (x := q) trivial
  show ξ p ∈ U
  rw [← e]
  exact this
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
