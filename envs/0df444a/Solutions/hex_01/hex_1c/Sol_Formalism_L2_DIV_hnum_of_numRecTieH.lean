-- Prove2me | solution 1 for Formalism.L2.DIV.hnum_of_numRecTieH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:07.068705+00:00
-- url     : https://prove2.me/submissions/19f77a38-21b8-4dbd-b30e-a68f1ddb8e05

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_1a.hex_a3.Thm_Formalism_L2_DIV_NumTieH_hB_eq
import Theorems.hex_e3.hex_98.Thm_Formalism_L2_DIV_NumTieH_hX_eq
import Theorems.hex_55.hex_5c.Thm_Formalism_L2_DIV_RecNums_ofNum_hu
import Theorems.hex_80.hex_aa.Thm_Formalism_L2_DIV_ofRecord_hA
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution (Nd : NumDatum) {J : Type} [Fintype J] (eJ : J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ)
    (Nc lam0 C0 ce Ch Sw C1 : ℝ) (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1) {D : D7} (L : SizeData₂ D) (u : D.what₂.Word)
    (Del h0 : ℕ) (t : NumRecTieH Nd L u δ Tl Del h0) :
    (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).hu =
      DV.SZbP D L Ch u + (∑ j ∈ SizeData₂.lifts D, DV.kernelPlaceMeanBound D L Ch u j) - ∑ j ∈ SizeData₂.lifts D, DV.L6lo D L Ch j := by
  obtain ⟨hNd, hδ, hT, hDel, hEta⟩ := t
  subst hNd
  obtain rfl := eq_of_heq hδ
  subst hT
  rw [RecNums.ofNum_hu]
  unfold NumDatum.hU
  rw [← ofRecord_hA D L Del h0 hDel hEta]
  have sB : ∑ j ∈ (ofRecord D L Del h0).lifts, (ofRecord D L Del h0).hB Ch (letterOf D L Del h0 u) j =
      ∑ j ∈ SizeData₂.lifts D, DV.kernelPlaceMeanBound D L Ch u j :=
    Finset.sum_congr rfl fun j _ => NumTieH.hB_eq D L Del h0 hDel Ch u j
  have sX : ∑ j ∈ (ofRecord D L Del h0).lifts, (ofRecord D L Del h0).hX Ch j = ∑ j ∈ SizeData₂.lifts D, DV.L6lo D L Ch j :=
    Finset.sum_congr rfl fun j hj => by
      have hj' : 1 ≤ j ∧ j ≤ D.R.m := Finset.mem_Icc.1 hj
      exact NumTieH.hX_eq D L Del h0 Ch hj'.1 hj'.2
  rw [sB, sX]
end Formalism.L2.DIV
