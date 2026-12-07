-- Prove2me | solution 2 for Formalism.L2.Col.roundPk_dualP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:49:06.081314+00:00
-- url     : https://prove2.me/submissions/7d05d88a-0b67-4f93-b47b-dae82c9300ca

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_55.hex_d1.Thm_Formalism_L2_Col_rf_gramKd_one
import Theorems.hex_38.hex_a0.Thm_Formalism_L2_Col_rf_hdualFr_tauLat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_21.hex_a5.Thm_Formalism_L2_Col_roundPk_del_le
import Theorems.hex_f7.hex_a1.Thm_Formalism_L2_DIV_dualFrHdual
import Theorems.hex_52.hex_99.Thm_Formalism_L2_DIV_dualFrLattice
import Theorems.hex_be.hex_13.Thm_Formalism_L2_DIV_nabDelDual
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_e4.hex_75.Thm_Formalism_L2_DIV_pairNondeg
import Theorems.hex_ad.hex_07.Thm_Formalism_L2_DIV_pairSymm
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hl : ∀ d, Submodule.IsLattice X.E (L d))
    (hu : ∀ d, IsUnimodular (hStd X.E n) (L d)) : (roundPk X lam L).DualP where
  symm := pairSymm X.K X.Tau n lam _ fun τ => by rw [rf_gramKd_one, Matrix.conjTranspose_one]
  nondeg := pairNondeg X.K X.Tau n lam _ fun τ => by rw [rf_gramKd_one, Matrix.det_one]; exact isUnit_one
  nab_lat d := (nabDelLattice X.K X.Tau n lam _ fun τ =>
    (dualFrLattice X.K n 1 _ (by rw [Matrix.det_one]; exact isUnit_one)
      (tauLatLattice X.E X.K X.Tau n X.emb τ _ (hl d))).1).1
  del_le := roundPk_del_le X lam L
  dual d := by
    have hlat : ∀ τ, Submodule.IsLattice X.K (dualFr (tauLat X.emb τ (L d))) := fun τ =>
      (dualFrLattice X.K n 1 _ (by rw [Matrix.det_one]; exact isUnit_one)
        (tauLatLattice X.E X.K X.Tau n X.emb τ _ (hl d))).1
    have h := (nabDelDual X.K X.Tau n lam (gramKd X.emb 1) (fun τ => dualFr (tauLat X.emb τ (L d)))
      (fun τ => by rw [rf_gramKd_one, Matrix.conjTranspose_one])
      (fun τ => by rw [rf_gramKd_one, Matrix.det_one]; exact isUnit_one) hlat).1
    show Formalism.HermitianLatticesTheory.dual (pairK lam (gramKd X.emb 1)) (nabK lam fun τ => dualFr (tauLat X.emb τ (L d))) =
      delK lam fun τ => dualFr (tauLat X.emb τ (L d))
    rw [h]
    congr 1
    funext τ
    have h2 := dualFrHdual X.K n (1 : Matrix (Fin n) (Fin n) X.K) (tauLat X.emb τ (L d)) Matrix.conjTranspose_one
      (by rw [Matrix.det_one]; exact isUnit_one) (tauLatLattice X.E X.K X.Tau n X.emb τ _ (hl d))
    rw [inv_one, Matrix.transpose_one, rf_hdualFr_tauLat hX (hl d) (hu d)] at h2
    rw [rf_gramKd_one, h2]
end Formalism.L2.Col
