-- Prove2me | solution 1 for HeightCancellation.G.flagW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:29:19.537666+00:00
-- url     : https://prove2.me/submissions/dfce4cfe-9a4e-49b0-b9f2-b88cb03c5a4a

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_fd.hex_73.Thm_HeightCancellation_G_bmul
import Theorems.hex_5a.hex_92.Thm_HeightCancellation_G_mapT
import Theorems.hex_1c.hex_a8.Thm_HeightCancellation_G_bdA
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_PB_colFrame_mul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_af.hex_0a.Thm_HeightCancellation_G_map_colFrame
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {M : FlagModel y (CMType H) (D.p + D.q) D.p} {𝔐 : HodgeCpt Y S M.x} {tie : FlagTie M 𝔐} {𝔐' : HodgeCpt Y S y}
  {Fl : 𝔐'.Flag} {pr : 𝔐'.X ⟶ 𝔐.X} {j : 𝔐.Li →+ 𝔐'.Li} {F : FrameData ι (CMType H) (D.p + D.q) M.Ω M.blk}
namespace HeightCancellation.G
theorem _root_.solution (ht : Tot tie 𝔐' Fl pr j) (hF : M.IsFrame F) (τ : CMType H) :
    Fl.b (.inl τ) = colFrame (fun a => j (tie.wFrame F τ a)) (wBlock (((F.T τ).map (algebraMap M.Ω Φ))⁻¹ * M.g τ)) := by
  funext k
  rw [ht.2.2.1 τ k, FlagTie.wFrame, map_colFrame ht.1.2.2.2.1.1, ← colFrame_mul,
    show (wBlock (F.T τ)).map (algebraMap M.Ω Φ) = wBlock ((F.T τ).map (algebraMap M.Ω Φ)) from rfl,
    ← (bmul (mapT hF τ).1 (bdA hF τ).1).2, Matrix.mul_nonsing_inv_cancel_left _ _ (mapT hF τ).2]
end HeightCancellation.G
