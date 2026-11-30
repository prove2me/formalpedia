-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.isFrameAt_of_goodAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:31.933651+00:00
-- url     : https://prove2.me/submissions/b269f3c5-b343-4f5b-9912-f41bf7d28825

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_63.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_frame_of_cols
import Theorems.hex_50.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_frame_unmap
import Theorems.hex_c3.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_chartX_ne
import Theorems.hex_e2.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_colW
import Theorems.hex_39.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_colO
import Theorems.hex_9e.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_inW_injective
import Theorems.hex_19.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_inO_injective
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_mem_regAt
import Theorems.hex_cd.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_RegAt_mem_regAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_83.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_inBlockChart_iff_X_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)), FormsOK 𝔐 bW bO m φ → CoordTie ℤ 𝔐.ξ (seg (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀)) → ∀ h : ModelOK (aOf 𝔐 bW bO φ) x₀ m, ∀ (q : Cpt 𝔐.ξ) (F : FrameData (idx (p := D.p) (q := D.q) J₀ n) (CMType H) (D.p + D.q) Ω (blkF (CMType H) D.p D.q K₀)), (model (aOf 𝔐 bW bO φ) x₀ m h).IsFrame F → (model (aOf 𝔐 bW bO φ) x₀ m h).GoodAt F (ptIdeal 𝔐.ξ (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀) q) → ∀ τ, (𝔐.V (.inl τ)).IsFrameAt (colFrame (fun a => (bW τ a : 𝔐.Li)) (wBlock (F.T τ))) q ∧ (omBundle 𝔐 τ).IsFrameAt (colFrame (bO τ) (omBlock (F.T τ))) q := by
  intro E _ _ _ H D l Xo c Y S Ω _ _ K₀ _ J₀ _ x₀ 𝔐 bW bO n m φ hforms htie h q F hF hG τ
  have hF' : FrameIds (aOf 𝔐 bW bO φ) x₀ m F := hF
  have hch := (inBlockChart_iff_X_notMem htie q F.c).2 hG.1
  have hR : BaseGood (aOf 𝔐 bW bO φ) x₀ (regAt 𝔐.ξ q) F :=
    ⟨fun k => hch k, fun t I => ⟨RegAt.mem_regAt htie (hG.2.1 t I).1, RegAt.mem_regAt htie (hG.2.1 t I).2⟩,
      fun r hr => ⟨(hG.2.2 r hr).1, RegAt.mem_regAt htie (hG.2.2 r hr).2.1,
        RegAt.mem_regAt htie (hG.2.2 r hr).2.2⟩⟩
  have hc : InChart 𝔐.ξ (seg x₀) (c₀ F) q := by
    refine ⟨chartX_ne hR, fun c' => ?_⟩
    show (∏ k, x₀ ⟨k, c' k⟩) / (∏ k, x₀ ⟨k, c₀ F k⟩) ∈ regAt 𝔐.ξ q
    rw [← Finset.prod_div_distrib]
    exact prod_mem fun k _ => (hR.1 (inlB k)).2 (c' k)
  obtain ⟨hvb, hbas, htw, -⟩ := hforms
  have key : ∀ (s : CMType H ⊕ CMType H) (T : Matrix (Fin (rk (CMType H) D.p D.q s)) (Fin (rk (CMType H) D.p D.q s)) Ω),
      (rk (CMType H) D.p D.q s = 0 ∨ ColFac (regAt 𝔐.ξ q) (aOf 𝔐 bW bO φ s * T) (chartX x₀ F ^ m s)) →
      (LL 𝔐 s).IsFrameAt (colFrame (cc 𝔐 bW bO s) T) q := by
    intro s T hT
    obtain ⟨U, hU, b, hb, hf⟩ := hvb s q (Set.mem_univ _)
    have hfr := hf q (Set.mem_univ _) hU
    rcases hT with h0 | hT
    · have : colFrame (cc 𝔐 bW bO s) T = b := funext fun a => absurd a.2 (by omega)
      rw [this]
      exact hfr
    · exact frame_of_cols (htw s) hc hfr (hbas s).1 ((hbas s).2.trans hb.symm) hT
  constructor
  · have h1 := key (.inl τ) (wBlock (F.T τ)) (by
      rcases Nat.eq_zero_or_pos D.p with h0 | hp
      · exact .inl h0
      · exact .inr (colW hF' hR τ hp))
    have e : (fun b => inW 𝔐 (colFrame (fun a => (bW τ a : 𝔐.Li)) (wBlock (F.T τ)) b)) =
        colFrame (cc 𝔐 bW bO (.inl τ)) (wBlock (F.T τ)) := by
      funext b
      unfold colFrame
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    refine frame_unmap (inW_injective 𝔐) ?_
    rw [e]
    exact h1
  · have h1 := key (.inr τ) (omBlock (F.T τ)) (by
      rcases Nat.eq_zero_or_pos D.q with h0 | hq
      · exact .inl h0
      · exact .inr (colO hF' hR τ hq))
    have e : (fun b => inO 𝔐 τ (colFrame (bO τ) (omBlock (F.T τ)) b)) =
        colFrame (cc 𝔐 bW bO (.inr τ)) (omBlock (F.T τ)) := by
      funext b
      unfold colFrame
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    refine frame_unmap (inO_injective 𝔐 τ) ?_
    rw [e]
    exact h1
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
