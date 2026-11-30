-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.ModelTest.pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:57:41.766524+00:00
-- url     : https://prove2.me/submissions/9af31c57-b40f-4524-a069-57dbb5448275

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ModelTest
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐} {p : ℕ} {o : Type} [CommRing o] [Algebra o Ω]
  {Dc Dc' : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0},
      HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)}
namespace GlobalTheory.CompanionTheory.Ar.HT.ModelTest
theorem _root_.solution (hp : p.Prime) (h : IsHTFamily 𝔐 p o Dc) (s) (q : Cpt 𝔐.ξ) (hs : InChart 𝔐.ξ (mseg y) s.1 q)
    (hq : InFibre 𝔐.ξ p q) (w) (hw : w ∈ (Dc s).om) : (p ^ 𝔐.R p) • w ∈ omP 𝔐 p q := by
  rw [h.om'_loc s q hs hq]
  apply Submodule.subset_span
  show (p ^ 𝔐.R p) • w ∈ (Dc s).om'
  unfold GlobalTheory.CompanionTheory.Ar.HT.HTChart.om'
  apply Submodule.mem_sup_right
  refine ⟨w, hw, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
end GlobalTheory.CompanionTheory.Ar.HT.ModelTest
