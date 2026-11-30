-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LineDefect.evS_coneS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:21:07.370225+00:00
-- url     : https://prove2.me/submissions/d722ee42-c0ea-4b49-bde3-926844280655

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineDefect
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable (S : Subring Ω) (φ : S →+* ℂ) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (w : (Σ k, ι k) → ℂ)
  (r : (Σ k, ι k) → S)
variable {S φ y c w r}
namespace GlobalTheory.CompanionTheory.Ar.LineDefect
theorem _root_.solution (hw : ∀ p, w ⟨p.1, c p.1⟩ * φ (r p) = w p) (s : MRing ι) :
    evS S φ c w (coneS S r s) = evC w s := by
  have e : (evS S φ c w).comp (coneS S r).toRingHom =
      (MvPolynomial.eval w).comp (MvPolynomial.map (Int.castRingHom ℂ)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun p => ?_
    simp [coneS, evS, hw p]
  exact RingHom.congr_fun e s
end GlobalTheory.CompanionTheory.Ar.LineDefect
