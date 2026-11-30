-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FamilyHypotheses.tiedZStP_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:27:01.9946+00:00
-- url     : https://prove2.me/submissions/9021d06e-b948-4fd5-8870-4d5400a1989b

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Theorems.hex_4f.hex_c0.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_tiedZ_iff
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size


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
theorem _root_.solution {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ} {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT Gc : ℝ}
    (hS : ScalStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT) (h2n : IntegralityAtPrime F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT)
    (hG : ∀ po ∈ ({D.host.pde, D.host.pde'} : Set ℕ), ∀ PLam : ℝ, PLam ≤ 1009 * Zb D large₂ → WeightAlgebra.Gc large₂ (toWeightFamilies F) PLam po ≤ Gc) :
    TiedZStP F I dat hI iW hiW hinj EX p large₂ H C2 A2 CR CT Gc := by
  intro hown j h1 h2 ka wL wF T nP nW h0 hp hc
  obtain ⟨_, _, _, _, _, po, hpo, _, PLam, hPL, _, _, ⟨Sh, hsub, hspan, hmean⟩, _⟩ := hS hown j h1 h2 ka wL wF T nP nW h0 hp hc
  have hM := (h2n hown j h1 h2 ka wL wF T nP nW h0 hp).2.2.1
  exact ⟨Sh, hspan, fun G hGm hz => (tiedZ_iff G _ T Gc).2 ⟨fun k => ⟨hsub (Finset.mem_coe.2 (hGm k)), hM (hsub (Finset.mem_coe.2 (hGm k))),
    (hmean _ (hGm k)).trans (mul_le_mul_of_nonneg_right (hG po hpo PLam hPL) (zero_le_one.trans (WeightFamilies.Wt.one_le_size _)))⟩, hz⟩⟩
end Formalism.MainNotions.Gaps.FamilyHypotheses
