-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.ModelTest.side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:24.866478+00:00
-- url     : https://prove2.me/submissions/77902994-6f18-4097-9a56-2e0d9edec8d1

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
theorem _root_.solution (h : IsHTFamily 𝔐 p o Dc) (s) (σ : 𝓞 E →+* Ω) (w : Module.Dual Ω 𝔐.Li)
    (hw : ∀ a, (Dc s).ρΩ a w = σ a • w) (t : CMType H ⊕ CMType H) (e : 𝔐.Li) (he : e ∈ 𝔐.Vgen t)
    (hne : w e ≠ 0) (a : 𝓞 E) : 𝔐.emb t (H.bar a) = σ a := by
  have h1 := congrArg (fun f : Module.Dual Ω 𝔐.Li => f e) ((h.act s a w).symm.trans (hw a))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  have he' : e ∈ GlobalTheory.CompanionTheory.Ar.eigSp 𝔐.ρ (𝔐.emb t) := he
  have h2 : 𝔐.ρ (H.bar a) e = 𝔐.emb t (H.bar a) • e := by
    have h3 := (Submodule.mem_iInf _).1 he' (H.bar a)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h3
    simpa using h3
  rw [h2, map_smul, smul_eq_mul] at h1
  exact mul_right_cancel₀ hne h1
end GlobalTheory.CompanionTheory.Ar.HT.ModelTest
