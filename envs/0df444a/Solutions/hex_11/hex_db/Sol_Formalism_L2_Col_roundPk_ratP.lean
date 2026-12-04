-- Prove2me | solution 1 for Formalism.L2.Col.roundPk_ratP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:29:00.692331+00:00
-- url     : https://prove2.me/submissions/c76c77ac-9fde-418d-8cfe-9fed4732b395

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_7c.hex_6d.Thm_Formalism_L2_Col_rf_emb_mem_cmMax
import Theorems.hex_55.hex_d1.Thm_Formalism_L2_Col_rf_gramKd_one
import Theorems.hex_a5.hex_8d.Thm_Formalism_L2_Col_rf_one_entry_mem
import Theorems.hex_0f.hex_d3.Thm_Formalism_L2_Col_rf_one_map_posDef
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_db.hex_76.Thm_Formalism_L2_DIV_actRat
import Theorems.hex_9e.hex_ed.Thm_Formalism_L2_DIV_embGL_coe
import Theorems.hex_53.hex_6e.Thm_Formalism_L2_DIV_embGL_inv
import Theorems.hex_1d.hex_16.Thm_Formalism_L2_DIV_invTrK_coe
import Theorems.hex_f2.hex_96.Thm_Formalism_L2_DIV_pairPos
import Theorems.hex_c1.hex_ef.Thm_Formalism_L2_DIV_pairRat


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
theorem _root_.solution (hX : X.Ok) : (roundPk X lam L).RatP where
  pair_rat i j := pairRat X.K X.Tau n lam (cmMax X.K) _ (fun τ a b => by rw [rf_gramKd_one]; exact rf_one_entry_mem _ a b) i j
  act_rat γ i j := actRat X.K X.Tau n lam (cmMax X.K) _ (fun τ a b => by
    show ((invTrK (embGL X.emb (ufGL X.E n γ)) τ : GL (Fin n) X.K) : Matrix (Fin n) (Fin n) X.K) a b ∈ cmMax X.K
    rw [invTrK_coe, embGL_inv, embGL_coe]
    exact rf_emb_mem_cmMax hX τ _) i j
  pos v := pairPos X.K X.Tau n lam _ v.embedding fun τ => by rw [rf_gramKd_one]; exact rf_one_map_posDef _
end Formalism.L2.Col
