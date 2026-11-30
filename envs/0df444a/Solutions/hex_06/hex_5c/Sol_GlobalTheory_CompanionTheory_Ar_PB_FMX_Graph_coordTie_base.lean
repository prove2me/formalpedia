-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph.coordTie_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:19:14.502379+00:00
-- url     : https://prove2.me/submissions/08cef67f-33d5-478c-a284-9cfc70e50512

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e6.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetT
import Definitions.hex_9e.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_coordTie_seg_xb
import Theorems.hex_fb.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_exists_inChart_minors_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)), FormsOK 𝔐 bW bO m φ → CoordTie ℤ 𝔐.ξ (seg (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) := by
  intro E _ _ _ H D l Xo c Y S Ω _ _ K₀ _ J₀ _ x₀ 𝔐 bW bO n m φ hF
  obtain ⟨hvb, hbas, htw, -⟩ := hF
  refine coordTie_seg_xb 𝔐.ξ _ x₀ 𝔐.tie fun t P => ?_
  obtain ⟨c', hc'⟩ := 𝔐.tie.cover P
  exact exists_inChart_minors_cast 𝔐.tie.gen _ (LL 𝔐 t.1.1) t.1.2.2 t.2 (VV 𝔐 t.1.1) (φ t.1.1)
    (cc 𝔐 bW bO t.1.1) (hvb _) (htw _) (hbas _).2 P c' hc'
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
