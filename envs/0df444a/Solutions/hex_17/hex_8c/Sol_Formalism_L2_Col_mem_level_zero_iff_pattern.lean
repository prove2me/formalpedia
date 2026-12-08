-- Prove2me | solution 1 for Formalism.L2.Col.mem_level_zero_iff_pattern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:22.074483+00:00
-- url     : https://prove2.me/submissions/1baa556f-665d-484a-b126-61dbabeabc01

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_b2.hex_47.Thm_Formalism_L2_Col_sl_ocbM
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {n k rS t : ℕ} (hn : n = k) (M : GL (Fin n) κ) : M ∈ HX κ n k t 0 ↔ ocbXPat k rS 0 t M := by
  subst hn
  have hf : ∀ x : Fin n, fine (n + 0) [] x.val = x.val := fun x => fine_self_lt (by omega)
  constructor
  · rintro ⟨hB, hd⟩
    refine ⟨fun p hp => ?_, fun p p' hp hp' hne hnz => ?_⟩
    · rw [sl_ocbM M ⟨p, by omega⟩ ⟨p, by omega⟩]
      exact hd ⟨p, by omega⟩ hp
    · unfold ocbXAllow
      rw [if_pos (by omega)]
      left
      by_contra hlt
      apply hnz
      rw [sl_ocbM M ⟨p, hp⟩ ⟨p', hp'⟩]
      apply hB
      show fine (n + 0) [] p' < fine (n + 0) [] p
      rw [hf ⟨p', hp'⟩, hf ⟨p, hp⟩]
      show p' < p
      omega
  · rintro ⟨hd, ho⟩
    refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
    · have hij' : fine (n + 0) [] j.val < fine (n + 0) [] i.val := hij
      rw [hf, hf] at hij'
      by_contra hnz
      have := ho i.val j.val i.2 j.2 (fun e => by omega) (by rw [sl_ocbM]; exact hnz)
      unfold ocbXAllow at this
      rw [if_pos (by omega)] at this
      omega
    · have := hd i.val hi
      rw [sl_ocbM] at this
      exact this
end Formalism.L2.Col
