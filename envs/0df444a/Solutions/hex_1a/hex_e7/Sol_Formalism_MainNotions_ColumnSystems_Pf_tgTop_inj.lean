-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tgTop_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:37:51.967482+00:00
-- url     : https://prove2.me/submissions/8d05e633-713d-41fc-84e9-77a16a171a08

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Theorems.hex_6a.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_end_ne_odd
import Theorems.hex_37.hex_cf.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgTop_mem
import Theorems.hex_32.hex_20.Thm_Formalism_MainNotions_ColumnSystems_Pf_segVars_disj
import Theorems.hex_8a.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_topOdd_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) : Function.Injective (tgTop X) := by
  rintro ⟨j, a⟩ ⟨j', a'⟩ h
  have hj : j = j' := by
    by_contra hne
    have h1 := tgTop_mem X ⟨j, a⟩ true 0
    have h2 := tgTop_mem X ⟨j', a'⟩ true 0
    rw [← h] at h2
    exact Set.disjoint_left.1 (segVars_disj X j j' hne) h1 h2
  subst hj
  cases a with
  | none =>
    cases a' with
    | none => rfl
    | some i => exact absurd h (tg_end_ne_odd X j i)
  | some i =>
    cases a' with
    | none => exact absurd h.symm (tg_end_ne_odd X j i)
    | some i' => rw [topOdd_inj X j h]
end Formalism.MainNotions.ColumnSystems.Pf
