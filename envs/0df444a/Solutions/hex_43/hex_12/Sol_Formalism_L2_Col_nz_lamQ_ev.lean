-- Prove2me | solution 1 for Formalism.L2.Col.nz_lamQ_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:35:54.898153+00:00
-- url     : https://prove2.me/submissions/457f4aa4-ed79-44b9-adac-c4f8e81e0bf9

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_b1.hex_e6.Thm_Formalism_L2_Col_nz_pM_bt
import Theorems.hex_f0.hex_44.Thm_Formalism_L2_Col_nz_blkDet
import Theorems.hex_19.hex_d9.Thm_Formalism_L2_Col_nz_coarse_two_perm
import Theorems.hex_da.hex_8f.Thm_Formalism_L2_Col_lamQ_apply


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
variable {n : ℕ}
variable {κ K : Type} [CommRing κ] [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {a b : ℕ} (hn : n ≤ a + b) (s : Equiv.Perm (Fin n)) (hfix : ∀ x : Fin n, x.val < a → s x = x) :
    ∃ ε : ℤˣ, ∀ (κ : Type) [CommRing κ] (ξ : κˣ →* Kˣ),
      (⟨HQ κ n a b, lamQ ξ n a b⟩ : Lev κ K n).ev (permGL κ s) = ξ (sgnU κ ε) := by
  obtain ⟨ε, hε⟩ := nz_blkDet (β := coarse a [b]) s (nz_coarse_two_perm hn s hfix) 1
  refine ⟨ε, fun κ _ ξ => ?_⟩
  have hm : permGL κ s ∈ HQ κ n a b := nz_pM_bt κ s (nz_coarse_two_perm hn s hfix)
  rw [Lev.ev_of_mem _ hm]
  show lamQ ξ n a b ⟨permGL κ s, hm⟩ = _
  rw [lamQ_apply, hε κ]
end Formalism.L2.Col
