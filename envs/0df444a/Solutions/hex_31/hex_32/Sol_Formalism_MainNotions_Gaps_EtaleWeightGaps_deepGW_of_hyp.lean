-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:57.241232+00:00
-- url     : https://prove2.me/submissions/e46c96c5-3942-4708-aa96-23b9f2d1e537

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
import Theorems.hex_e7.hex_26.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepGW_of_setC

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
    Summable (fun la => (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * (X j h1 h2).lN la) ∧
      ∑' la, (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * (X j h1 h2).lN la ≤
        G.rz * ((2 * Gc + Prw + WeightFamilies.PP0v D large₂ K.CL K.AL * (1 + Real.log ka.size) + 3 / 2 * (Pd + PO D large₂)) * ka.size) :=
  deepGW_of_setC large₂ (X j h1 h2) h1 h2 G S K.CRm T nP nW h0 H.CK H.C1 H.A1 c Gc Prw Ch Ah K.Cf K.Af K.CG K.AG K.CL K.AL Pd
    hH.2.1 hT hI hP.2.2.1 hP.2.2.2.1 hA.1 hA.2.2.2.2.1 hA.2.1.2
end Formalism.MainNotions.Gaps.EtaleWeightGaps
