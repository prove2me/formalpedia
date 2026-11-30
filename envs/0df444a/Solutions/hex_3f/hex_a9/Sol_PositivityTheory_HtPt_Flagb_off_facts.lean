-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.off_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:36:24.577145+00:00
-- url     : https://prove2.me/submissions/1c9e2344-ff37-4c0a-852e-0ddee7bf8fb4

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
import Theorems.hex_2e.hex_00.Thm_PositivityTheory_HtPt_Flagb_diff_facts
import Theorems.hex_c6.hex_88.Thm_PositivityTheory_HtPt_Flagb_exists_nat_diff
import Theorems.hex_b5.hex_89.Thm_PositivityTheory_HtPt_Flagb_unitAt_nat
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐}
variable {p : ℕ} {o : Type} [CommRing o] [Algebra o Ω]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution {A : Subalgebra o Ω} {σ : E →+* Ω} {ds : A} (h : GeneratesDiff σ ds) {q : Cpt 𝔐.ξ}
    (hA : ∀ a ∈ A, a ∈ regAt 𝔐.ξ q) (hz : OverZp 𝔐 p q) (hf : ¬ InFibre 𝔐.ξ p q) :
    unitAt 𝔐.ξ q (ds : Ω) ∧ ∀ x : E, σ x ∈ regAt 𝔐.ξ q := by
  obtain ⟨h1, h0, -⟩ := diff_facts h
  have key : ∀ x : E, ∃ u ∈ regAt 𝔐.ξ q, σ x = u * ds := by
    intro x
    obtain ⟨n, hn, δ, hδ, hx⟩ := exists_nat_diff x
    obtain ⟨a, ha⟩ := h1 δ hδ
    have hu := unitAt_nat q n hn fun r hr _ => by
      by_contra hr'
      exact hf (hz r hr hr' ▸ hr')
    refine ⟨(n : Ω)⁻¹ * a, mul_mem hu.2.2 (hA _ a.2), ?_⟩
    rw [_root_.mul_assoc, ← ha, hx, map_mul, map_natCast, inv_mul_cancel_left₀ hu.1]
  refine ⟨⟨h0, hA _ ds.2, ?_⟩, fun x => ?_⟩
  · obtain ⟨u, hu, h2⟩ := key 1
    rw [map_one] at h2
    rwa [← eq_inv_of_mul_eq_one_left h2.symm]
  · obtain ⟨u, hu, h2⟩ := key x
    rw [h2]; exact mul_mem hu (hA _ ds.2)
end PositivityTheory.HtPt.Flagb
