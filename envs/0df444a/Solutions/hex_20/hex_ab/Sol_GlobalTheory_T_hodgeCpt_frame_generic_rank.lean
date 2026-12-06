-- Prove2me | solution 1 for GlobalTheory.T.hodgeCpt_frame_generic_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:27.142502+00:00
-- url     : https://prove2.me/submissions/eb35e614-8016-487d-ba2e-a705d6a8a5bd

import Mathlib
import Definitions.hex_a6.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameGenericRank
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_18.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameGenericRankStatement
import Theorems.hex_1d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_hasSncBoundary_reTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)) (ht : CoordTie ℤ 𝔐.ξ (seg (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀))) (e : ℕ), HasSncBoundary 𝔐 e → HasSncBoundary (reTie 𝔐 (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀) ht) e := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.hasSncBoundary_reTie | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.hasSncBoundary_reTie | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.hasSncBoundary_reTie <;> assumption)
end _root_.GlobalTheory.T
