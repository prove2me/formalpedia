-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FamilyHypotheses.tiedThStP_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:25:37.433737+00:00
-- url     : https://prove2.me/submissions/a536060f-1063-4014-b4d1-dfc90f726008

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)
namespace Formalism.MainNotions.Gaps.FamilyHypotheses
theorem _root_.solution {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ} {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT Gc : ℝ} :
    TiedThStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT Gc ↔
      (OwnPr D p →
      ∀ j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ),
        HypPage large₂ (toWeightAlgebra F I dat hI iW hiW j h1 h2) H C2 A2 CR CT ka wL wF T nP nW h0 →
        SupBoundPageRows D large₂ ka →
        ShortG (toWeightAlgebra F I dat hI iW hiW j h1 h2) wF
          ((toWeightAlgebra F I dat hI iW hiW j h1 h2).Thc (Formalism.MainNotions.DIV.Cons.scalOfP (toWeightFamilies F) hinj EX p ka wL wF T).sF wF) (Gc * wF.size)) := by
  constructor
  · intro h hown j h1 h2 ka wL wF T nP nW h0 hp hc
    obtain ⟨Sh, hs, hG⟩ := h hown j h1 h2 ka wL wF T nP nW h0 hp hc
    have key := fun g (hg : g ∈ Sh) => hG ⟨0, fun k => k.elim0, 1, fun _ => g, 0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      0, fun k => k.elim0, 0, 0, 0⟩ (fun _ => hg) 0
    exact ⟨Sh, fun g hg => (key g (Finset.mem_coe.1 hg)).1, hs, fun g hg => (key g hg).2⟩
  · intro h hown j h1 h2 ka wL wF T nP nW h0 hp hc
    obtain ⟨Sh, hsub, hs, hm⟩ := h hown j h1 h2 ka wL wF T nP nW h0 hp hc
    exact ⟨Sh, hs, fun G hG i => ⟨hsub (Finset.mem_coe.2 (hG i)), hm _ (hG i)⟩⟩
end Formalism.MainNotions.Gaps.FamilyHypotheses
