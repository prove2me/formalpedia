-- Prove2me | solution 1 for Formalism.L2.Col.LevFam.glue_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:28.966152+00:00
-- url     : https://prove2.me/submissions/6dd2900c-75ef-496e-8efa-4f38ed22c98b

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_aa.hex_1a.Thm_Formalism_L2_Col_LevFam_mem_at
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_Col_prod_uSG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n r : ℕ}
variable {SG0 Q : Finset (HeightOneSpectrum (𝓞 X.E))}
open Classical
namespace Formalism.L2.Col
namespace LevFam
theorem _root_.solution (h : r ≤ n) (TP TK : LevFam X.E X.K n SG0) (P : LevFam X.E X.K r SG0)
    (B : LevFam X.E X.K n Q) (H : ∀ w : SG0, Lev.Split (diagEmb _ h) (TP w) (TK w) (P w)) :
    LevFam.Split ((extGLG Q).comp (diagonalEmbeddingProduct SG0 h)) (TP.glue B) (TK.glue B) P where
  fac x := by
    have hx : ∀ w : SG0, x.1 (inlSG w) ∈ (TP w).H := fun w => by
      have := (TP.glue B).mem_at x (inlSG w)
      rw [LevFam.glue_of_mem TP B (inlSG w) w.2] at this
      exact this
    choose a ha k hk e1 e2 using fun w : SG0 => (H w).fac _ (hx w)
    let kk : GLG X.E n (uSG SG0 Q) := fun w => if hw : w.1 ∈ SG0 then k ⟨w.1, hw⟩ else x.1 w
    have hkk : kk ∈ (TK.glue B).grp := by
      intro w _
      by_cases hw : w.1 ∈ SG0
      · show kk w ∈ (TK.glue B w).H
        rw [LevFam.glue_of_mem TK B w hw, show kk w = k ⟨w.1, hw⟩ from dif_pos hw]
        exact hk _
      · show kk w ∈ (TK.glue B w).H
        rw [LevFam.glue_of_not TK B w hw, show kk w = x.1 w from dif_neg hw]
        have := (TP.glue B).mem_at x w
        rw [LevFam.glue_of_not TP B w hw] at this
        exact this
    have haa : a ∈ P.grp := fun w _ => ha w
    refine ⟨⟨a, haa⟩, ⟨kk, hkk⟩, ?_, ?_⟩
    · funext w
      by_cases hw : w.1 ∈ SG0
      · show x.1 w = extGLG Q (diagonalEmbeddingProduct SG0 h a) w * kk w
        rw [extGLG_of_mem _ w hw, show kk w = k ⟨w.1, hw⟩ from dif_pos hw]
        exact e1 ⟨w.1, hw⟩
      · show x.1 w = extGLG Q (diagonalEmbeddingProduct SG0 h a) w * kk w
        rw [extGLG_of_not _ w hw, show kk w = x.1 w from dif_neg hw, one_mul]
    · have E1 : (TP.glue B).chr x = ∏ w, (TP.glue B w).ev (x.1 w) := LevFam.chr_ev _ x
      have E2 : P.chr ⟨a, haa⟩ = ∏ w, (P w).ev (a w) := LevFam.chr_ev P ⟨a, haa⟩
      have E3 : (TK.glue B).chr ⟨kk, hkk⟩ = ∏ w, (TK.glue B w).ev (kk w) := LevFam.chr_ev _ ⟨kk, hkk⟩
      rw [E1, E2, E3, ← prod_uSG (Q := Q) fun w : SG0 => (P w).ev (a w), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w.1 ∈ SG0
      · have hkw : kk w = k ⟨w.1, hw⟩ := dif_pos hw
        rw [hkw, dif_pos hw, LevFam.glue_of_mem TP B w hw, LevFam.glue_of_mem TK B w hw]
        exact e2 ⟨w.1, hw⟩
      · have hkw : kk w = x.1 w := dif_neg hw
        rw [hkw, dif_neg hw, LevFam.glue_of_not TP B w hw, LevFam.glue_of_not TK B w hw, one_mul]
  emb a := by
    have hm : ((extGLG Q).comp (diagonalEmbeddingProduct SG0 h)) a.1 ∈ (TP.glue B).grp := by
      intro w _
      show extGLG Q (diagonalEmbeddingProduct SG0 h a.1) w ∈ (TP.glue B w).H
      by_cases hw : w.1 ∈ SG0
      · rw [LevFam.glue_of_mem TP B w hw, extGLG_of_mem _ w hw]
        exact ((H ⟨w.1, hw⟩).emb _ (P.mem_at a ⟨w.1, hw⟩)).1
      · rw [extGLG_of_not _ w hw]
        exact Subgroup.one_mem _
    refine ⟨hm, ?_⟩
    have E1 : (TP.glue B).chr ⟨_, hm⟩ = ∏ w, (TP.glue B w).ev (extGLG Q (diagonalEmbeddingProduct SG0 h a.1) w) := LevFam.chr_ev _ ⟨_, hm⟩
    rw [E1, LevFam.chr_ev P a, ← prod_uSG (Q := Q) fun w : SG0 => (P w).ev (a.1 w)]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : w.1 ∈ SG0
    · rw [dif_pos hw, LevFam.glue_of_mem TP B w hw, extGLG_of_mem _ w hw]
      exact ((H ⟨w.1, hw⟩).emb _ (P.mem_at a ⟨w.1, hw⟩)).2
    · rw [dif_neg hw, extGLG_of_not _ w hw, Lev.ev_of_mem _ (Subgroup.one_mem _)]
      exact map_one _
  sub k := by
    have hm : k.1 ∈ (TP.glue B).grp := by
      intro w _
      have := (TK.glue B).mem_at k w
      show k.1 w ∈ (TP.glue B w).H
      by_cases hw : w.1 ∈ SG0
      · rw [LevFam.glue_of_mem TK B w hw] at this
        rw [LevFam.glue_of_mem TP B w hw]
        exact ((H ⟨w.1, hw⟩).sub _ this).1
      · rw [LevFam.glue_of_not TK B w hw] at this
        rw [LevFam.glue_of_not TP B w hw]
        exact this
    refine ⟨hm, ?_⟩
    have E1 : (TP.glue B).chr ⟨_, hm⟩ = ∏ w, (TP.glue B w).ev (k.1 w) := LevFam.chr_ev _ ⟨_, hm⟩
    rw [E1, LevFam.chr_ev _ k]
    refine Finset.prod_congr rfl fun w _ => ?_
    have := (TK.glue B).mem_at k w
    by_cases hw : w.1 ∈ SG0
    · rw [LevFam.glue_of_mem TK B w hw] at this
      rw [LevFam.glue_of_mem TP B w hw, LevFam.glue_of_mem TK B w hw]
      exact ((H ⟨w.1, hw⟩).sub _ this).2
    · rw [LevFam.glue_of_not TP B w hw, LevFam.glue_of_not TK B w hw]
end LevFam
end Formalism.L2.Col
