-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:58.429005+00:00
-- url     : https://prove2.me/submissions/9228d6a6-7b9c-4b40-b886-843412452d15

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution {l : ℕ} (hl : l ≤ n) (f : Fin n → R) (hf : ∀ c : Fin n, l ≤ c.val → f c = 0) :
    ∑ c, f c = ∑ c' : Fin l, f (Fin.castLE hl c') := by
  have e : ∑ c' : Fin l, f (Fin.castLE hl c') =
      ∑ c ∈ Finset.univ.map ⟨Fin.castLE hl, Fin.castLE_injective hl⟩, f c := by
    rw [Finset.sum_map]; rfl
  rw [e]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro c _ hc
  apply hf
  by_contra h
  exact hc (Finset.mem_map.2 ⟨⟨c.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
end Formalism.L2.SG.Pf.AtPt
