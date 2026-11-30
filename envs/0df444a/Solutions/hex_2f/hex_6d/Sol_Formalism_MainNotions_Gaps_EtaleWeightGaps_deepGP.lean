-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:36.701898+00:00
-- url     : https://prove2.me/submissions/1311b7ec-061e-423c-beb9-c152fa8bb149

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
import Theorems.hex_53.hex_85.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepFinalP_adm
import Theorems.hex_19.hex_b1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vanishingOrder_le_weight_size
import Theorems.hex_9a.hex_3e.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_hwt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (large₂ : SizeData₂ D) (X : PJ D B P j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData X ka wL wF) (S : Scal B) (CRm : ℝ) (T nP nW : ℕ) (c Gc Prw Ch Ah Cf Af CG AG p Pd : ℝ)
    (hF : IsF' ka wL wF T nP) (hn : wL.n = nW) (hk : ka.n = nP + T * nW) (hD : WeightFamilies.dimY D j ≤ T) (hW : 0 < nW)
    (hT : G.Tied large₂ S CRm T c Gc Prw Ch Ah Cf Af) (hI : DeepIn X ka large₂ CG AG Pd) (hG0 : 0 ≤ Gc) (hP0 : 0 ≤ Prw)
    (hlat : WeightAlgebra.adm1 B)
    (hLAM : ∀ F : B.Cusp j ka, F ∈ B.Mlat j ka → F ≠ 0 → -(p * ka.size) ≤ WeightFamilies.meanLogSup B F)
    (hS2 : WeightFamilies.adm2 large₂ B CG AG) (hO : OPO large₂ B) :
    Summable (fun la => (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la) ∧
      ∑' la, (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la ≤
        G.rz * ((2 * Gc + Prw + p + 3 / 2 * (Pd + PO D large₂)) * ka.size) := by
  obtain ⟨-, hwM, hrw, hmx, hmxm, -, h0, hz, hWd, -⟩ := hT
  obtain ⟨⟨dH, Hm, hconj⟩, hSM, hd, hPd⟩ := hI
  have := deepFinalP_adm large₂ X h1 h2 ka wL (X.wF0 wL wF) (a0 D j T) (SizeBoundsAlt.hwt_of X ka wL wF T nP nW hF hn hk hD)
    G.w hwM G.th0 (fun k => (h0 k).2.1) G.alz (fun k => (h0 k).2.2.2) G.zc hz hWd hlat Hm hconj hSM p CG AG
    hLAM hS2 Gc Prw Pd hP0 G.mx hmx hmxm (fun k => (h0 k).2.2.1) (vanishingOrder_le_weight_size ka T nP nW hk hW) hrw hd hPd hO
  rwa [max_eq_left hG0] at this
end Formalism.MainNotions.Gaps.EtaleWeightGaps
