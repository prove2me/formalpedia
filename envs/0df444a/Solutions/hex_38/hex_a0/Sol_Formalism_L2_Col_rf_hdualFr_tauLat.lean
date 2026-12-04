-- Prove2me | solution 1 for Formalism.L2.Col.rf_hdualFr_tauLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:27:19.162568+00:00
-- url     : https://prove2.me/submissions/77279820-963b-477f-9bc2-d908f388d5ed

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_1d.hex_e1.Thm_Formalism_L2_Col_rf_gramK_one
import Theorems.hex_f7.hex_20.Thm_Formalism_L2_Col_rf_hform_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_30.hex_83.Thm_Formalism_L2_DIV_tauLatDual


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
theorem _root_.solution (hX : X.Ok) {N : Submodule (𝓞 X.E) (Sp X.E n)} (hl : Submodule.IsLattice X.E N)
    (hu : IsUnimodular (hStd X.E n) N) (τ : X.Tau) :
    hdualFr (1 : Matrix (Fin n) (Fin n) X.K) (tauLat X.emb τ N) = tauLat X.emb τ N := by
  have h := tauLatDual X.E X.K X.Tau n X.emb (starRingEnd X.E) τ (fun x => (hX.emb_star τ x).symm) 1 N N
    (by rw [Matrix.det_one]; exact isUnit_one) hl (fun y => by
      have hu' : dual (hStd X.E n) N = N := hu
      conv_lhs => rw [← hu', mem_dual]
      refine forall₂_congr fun x _ => ?_
      rw [rf_hform_one, Submodule.mem_one]
      rfl)
  rw [rf_gramK_one] at h
  exact h
end Formalism.L2.Col
