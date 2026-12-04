-- Prove2me | solution 1 for GlobalTheory.DivTransfer.hasDiv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:17.837495+00:00
-- url     : https://prove2.me/submissions/a23046f8-7dee-4d62-a9b4-6c27dcb6ab44

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_f1.hex_09.Thm_GlobalTheory_DivTransfer_exists_GLint
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
open IsDedekindDomain NumberField
namespace GlobalTheory.DivTransfer
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) {ϖ : P.adicCompletion E}
    (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (d : List ℤ) (g : GL (Fin n) (P.adicCompletion E)) :
    GlobalTheory.SphPar.HasDiv (Ov E P) d g ↔ ∃ a ∈ GLint (Fin n) (Ov E P), ∃ b ∈ GLint (Fin n) (Ov E P),
      (g : Matrix (Fin n) (Fin n) (P.adicCompletion E)) = (a : Matrix (Fin n) (Fin n) (P.adicCompletion E)) *
        Matrix.diagonal (fun i : Fin n => ϖ ^ d.getD i 0) * (b : Matrix (Fin n) (Fin n) (P.adicCompletion E)) := by
  refine ⟨?_, fun h => ⟨ϖ, hϖ, h⟩⟩
  rintro ⟨u, hu, a, ha, b, hb, e⟩
  have hu' : Valued.v u = Valued.v ϖ := hu.trans hϖ.symm
  have h0 : ϖ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have hu0 : u ≠ 0 := fun h => by
    rw [h, map_zero] at hu'
    exact (map_ne_zero _).2 h0 hu'.symm
  have hm : ∀ k : ℤ, (u / ϖ) ^ k ∈ Ov E P := fun k => by
    change Valued.v ((u / ϖ) ^ k) ≤ 1
    rw [map_zpow₀, map_div₀, hu', div_self ((map_ne_zero _).2 h0), one_zpow]
  have hd : ∀ (c : Fin n → ℤ) (i j : Fin n), Matrix.diagonal (fun i => (u / ϖ) ^ c i) i j ∈ Ov E P := fun c i j => by
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hm _
    · exact zero_mem _
  obtain ⟨c, hc, ec⟩ := exists_GLint (hd fun i => d.getD i 0) (hd fun i => -d.getD i 0) (by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (div_ne_zero hu0 h0))])
  refine ⟨a, ha, c * b, mul_mem hc hb, ?_⟩
  rw [e, Units.val_mul, ec, ← Matrix.mul_assoc, Matrix.mul_assoc a.1 _ (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  rw [← mul_zpow, mul_div_cancel₀ _ h0]
end GlobalTheory.DivTransfer
