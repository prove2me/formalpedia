-- Prove2me | solution 1 for Eight.ViaGrouping.psiLt_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:42:24.79303+00:00
-- url     : https://prove2.me/submissions/91e39f49-313f-4ecd-b53a-2af4a188d4e2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ac.hex_8d.Def_Eight_ViaGrouping_GridPsiDefs
import Definitions.hex_73.hex_c4.Def_Eight_ViaGrouping_LevelDefs
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Definitions.hex_77.hex_ba.Def_Eight_SecCrossing_Cert
import Definitions.hex_b1.hex_a6.Def_Eight_Level_Presents
import Definitions.hex_99.hex_09.Def_Eight_Level_Cert
import Mathlib.Tactic
import Definitions.hex_d2.hex_23.Def_Eight_ViaGrouping_GridPsi
import Theorems.hex_60.hex_1d.Thm_Eight_ViaGrouping_psiLt_eq
import Theorems.hex_cd.hex_e8.Thm_Eight_ViaGrouping_A_bitsOf
import Theorems.hex_7e.hex_b0.Thm_ClauseBound_Alg_GridNet_length_heG
import Theorems.hex_20.hex_03.Thm_ClauseBound_Alg_GridNet_nodeG_lt
import Theorems.hex_b0.hex_e9.Thm_ClauseBound_Alg_GridNet_stC_dec
import Theorems.hex_66.hex_9a.Thm_Eight_Level_digOf_le
import Theorems.hex_77.hex_9c.Thm_Groundwork_Grid_bitsOf_inj
import Theorems.hex_2e.hex_68.Thm_Groundwork_Grid_stC_dec
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_a3.hex_7c.Thm_P2M_Eight_Level_netOf__row_07c080f825b3
import Theorems.hex_11.hex_b2.Thm_P2M_Eight_rowNetwork___891e43b2654c
import Theorems.hex_2c.hex_92.Thm_P2M_Groundwork_Network___pull_e5947ed64801
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Stepped Eight.SecNetworks Eight.Level
namespace Eight.ViaGrouping
theorem _root_.solution {g lam : ℕ} (hlam : 1 ≤ lam) (y : ℕ) (Rm : Inst (Fin (g * g)) (List Bool)) {a b : Fin g} (hab : a < b) {z z' : List Bool}
    (hz : z.length = g * (g * g) * lam) (hz' : z'.length = g * (g * g) * lam) :
    psiLt g false lam y a b z z' = (netOfι g false lam y Rm).Ψ a b z z' := by
  have hl : ∀ (w : List Bool), w.length = g * (g * g) * lam → ∀ (o x i : Fin g), (heG g g lam w x (nodeG g false o i)).length = lam := fun w hw o x i =>
    length_heG (tr := false) hw x.2 (nodeG_lt (p := g) false o.2 i.2)
  have hd : ∀ (w : List Bool) (x : Fin g) (w' : Fin g × Fin g), (stC g g false lam).dec w x w' = Grid.bitsOf lam (heG g g lam w x (nodeG g false w'.1 w'.2)) :=
    fun w x w' => stC_dec g g false lam w x w'
  rw [psiLt_eq, netOfι_row]
  refine Eq.trans ?_ (Network.Ψ_pull (rowNetwork (gridR0 g g lam Rm) (digOf g lam y)) _ _ _ a b z z').symm
  refine Eq.trans ?_ (rowNetwork_Ψ hlam (gridR0 g g lam Rm) (digOf_le g lam y) hab _ _).symm
  congr 1
  · refine prod_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [hd, hd]
    exact (bitsOf_inj (hl z hz b i i) (hl z' hz' a i i)).symm
  · refine prod_congr rfl fun k _ => ?_
    rw [hd, hd, hd, hd, A_bitsOf _ (hl z hz b k.1 k.2) (hl z hz b k.2 k.1) (hl z' hz' a k.1 k.2) (hl z' hz' a k.2 k.1)]
    rfl
end Eight.ViaGrouping
