-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_hyp_PP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:13.673549+00:00
-- url     : https://prove2.me/submissions/8a1367f4-f355-4c4c-8d94-3613ddb65164

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
import Theorems.hex_31.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepGW_of_hyp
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR Bx CT : ℝ)
    (hA : AdmW large₂ X K H Ch Ah Cq Aq) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) {ka wL wF : WeightFamilies.Wt D j}
    (T nP nW : ℕ) (h0 : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : Hyp large₂ (X j h1 h2) H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus)
    (G : GlobalFamilyData (X j h1 h2) ka wL wF) (c Gc PH Prw Pet Pd : ℝ)
    (hT : G.Tied large₂ S K.CRm T c Gc Prw Ch Ah K.Cf K.Af) (hI : DeepIn (X j h1 h2) ka large₂ K.CG K.AG Pd)
    (hP : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka) :
    ∑' la, (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * (X j h1 h2).lN la ≤ G.rz * (WeightFamilies.PPv D large₂ C2 A2 * ka.size) :=
  (deepGW_of_hyp large₂ X K H Ch Ah Cq Aq C2 A2 CR Bx CT hA h1 h2 S T nP nW h0 nus hH G c Gc PH Prw Pet Pd hT hI hP).2.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hP.2.2.2.2.2.2.2.2.2.2.2.2.1 (zero_le_one.trans (WeightFamilies.Wt.one_le_size ka)))
      (Nat.cast_nonneg _))
end Formalism.MainNotions.Gaps.EtaleWeightGaps
