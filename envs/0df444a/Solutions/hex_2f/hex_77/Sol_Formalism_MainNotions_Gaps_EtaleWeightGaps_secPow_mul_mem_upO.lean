-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.secPow_mul_mem_upO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:17.235124+00:00
-- url     : https://prove2.me/submissions/621d7767-cde7-46bd-9938-eb6db824cd84

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Theorems.hex_f7.hex_fa.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_emb_mem_upO
import Theorems.hex_94.hex_83.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_mul_le
import Theorems.hex_36.hex_99.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_pow_le
import Theorems.hex_4e.hex_cc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sec_mem_upO
import Theorems.hex_28.hex_c3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_secPow_mem_upO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  {W : Submodule (𝓞 B.KO) (B.Cusp j wL)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hw : ∀ k, w k ∈ W) (al : Fin (WeightFamilies.dimY D j) → ℕ) {n : ℕ} (hn : ∑ i, al i ≤ n)
    {A : Submodule (𝓞 B.KO) X.Forms} {F : X.Forms} (hF : F ∈ A) :
    secPow X la w al * sec X la w 0 ^ (n - ∑ i, al i) * emb X la N F ∈ upO X la N (X.emb wL W ^ n * A) := by
  refine upO_mul_le la N _ _ (Submodule.mul_mem_mul (upO_pow_le la N _ _ ?_) (emb_mem_upO la N hF))
  have h := Submodule.mul_mem_mul (secPow_mem_upO (X := X) la w hw al)
    (Submodule.pow_mem_pow _ (sec_mem_upO (X := X) la w hw 0) (n - ∑ i, al i))
  rwa [← pow_add, Nat.add_sub_cancel' hn] at h
end Formalism.MainNotions.Gaps.EtaleWeightGaps
