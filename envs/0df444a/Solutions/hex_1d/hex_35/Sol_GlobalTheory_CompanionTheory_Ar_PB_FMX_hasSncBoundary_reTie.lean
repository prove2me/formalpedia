-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.hasSncBoundary_reTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:04.875205+00:00
-- url     : https://prove2.me/submissions/8800f858-8b9b-4c47-8b10-35743932a281

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
import Definitions.hex_e1.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexCoordsReindexed
import Definitions.hex_f5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsForComponent
import Definitions.hex_a6.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameGenericRank
import Theorems.hex_04.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_blkF_ne_inl
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5a.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_CoordsDown_coordsAt_down
import Theorems.hex_84.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_mem_mcPts_rename
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_54.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_PB_BasesOver_refl
import Theorems.hex_07.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_PB_HodgeOver_refl
import Theorems.hex_48.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_isSncModel_refine
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀) (bW : WBases 𝔐) (bO : OmBases 𝔐) (n m : CMType H ⊕ CMType H → ℕ) (φ : ∀ s, Fin (n s) → Module.Dual Ω (EE 𝔐)) (ht : CoordTie ℤ 𝔐.ξ (seg (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀))) (e : ℕ), HasSncBoundary 𝔐 e → HasSncBoundary (reTie 𝔐 (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀) ht) e := by
  intro E _ _ _ H D l Xo c Y S Ω _ _ K₀ _ J₀ _ x₀ 𝔐 bW bO n m φ ht e hs
  obtain ⟨bd, hsnc, hiff⟩ := hs
  let bk : K₀ → NonPluckerBlocks (blkF (CMType H) D.p D.q K₀) :=
    fun k => ⟨Sum.inl k, fun r => blkF_ne_inl (CMType H) D.p D.q k r⟩
  let bx : ∀ k, J₀ k ≃ baseIdx (idx (p := D.p) (q := D.q) J₀ n) (blkF (CMType H) D.p D.q K₀) (bk k) :=
    fun k => Equiv.refl _
  have hval : ∀ (k : K₀) (a : J₀ k),
      xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀ ⟨bk k, bx k a⟩ = x₀ ⟨k, a⟩ := fun _ _ => rfl
  have hreg : ∀ q' : Cpt 𝔐.ξ, (∀ r : ℕ, Nat.Prime r → ¬ InFibre 𝔐.ξ r q') →
      ∀ h : genPt 𝔐.ξ ⤳ (𝟙 𝔐.X : 𝔐.X ⟶ 𝔐.X) q'.1, regAt 𝔐.ξ q' = regAt 𝔐.ξ ⟨(𝟙 𝔐.X : 𝔐.X ⟶ 𝔐.X) q'.1, h⟩ :=
    fun _ _ _ => rfl
  have hinj : ∀ q₁ q₂ : Cpt 𝔐.ξ, (∀ r : ℕ, Nat.Prime r → ¬ InFibre 𝔐.ξ r q₁) →
      (𝟙 𝔐.X : 𝔐.X ⟶ 𝔐.X) q₁.1 = (𝟙 𝔐.X : 𝔐.X ⟶ 𝔐.X) q₂.1 → q₁ = q₂ :=
    fun _ _ _ h => Subtype.ext h
  have hsnc' := GlobalTheory.CompanionTheory.Ar.SncRefine.isSncModel_refine 𝔐.X 𝔐.X Ω 𝔐.ξ 𝔐.ξ (𝟙 _) K₀ J₀ x₀ _ _
    (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀) bk bx e bd 𝔐.all 𝔐.all 𝔐.tie ht (Category.comp_id _)
    hval hreg hinj hsnc
  unfold HasSncBoundary
  refine ⟨_, hsnc', fun z w hw => ?_⟩
  have hdown := GlobalTheory.CompanionTheory.Ar.CoordsDown.coordsAt_down 𝔐.X 𝔐.X Ω 𝔐.ξ 𝔐.ξ (𝟙 _) K₀ J₀ x₀ _ _
    (xb (p := D.p) (q := D.q) (aOf 𝔐 bW bO φ) x₀) bk bx z w 𝔐.all 𝔐.all 𝔐.tie.gen (Category.comp_id _) hval hreg hw
  have hnd1 : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 := fun k => (hw.1 k).imp fun _ h => h.ne_zero
  have hnd2 : ∀ k, ∃ i, w ⟨bk k, bx k i⟩ ≠ 0 := fun k => (hdown.1 k).imp fun _ h => h.ne_zero
  exact (GlobalTheory.CompanionTheory.Ar.EigBase.mem_mcPts_rename (fun p => (⟨bk p.1, bx p.1 p.2⟩ : Σ k, _)) bd w hnd1 hnd2).trans
    (hiff z _ hdown)
end GlobalTheory.CompanionTheory.Ar.PB.FMX
