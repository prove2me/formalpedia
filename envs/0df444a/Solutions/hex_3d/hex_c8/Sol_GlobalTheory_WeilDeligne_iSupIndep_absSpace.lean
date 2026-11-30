-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.iSupIndep_absSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:19.914029+00:00
-- url     : https://prove2.me/submissions/d70963af-68bf-49cd-940c-4419d19a9f82

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
theorem _root_.solution {V ι : Type*} [AddCommGroup V] [Module ℂ V] (f : End ℂ V) {r : ι → ℝ}
    (hr : Function.Injective r) : iSupIndep fun i => absSpace f (r i) := by
  intro i
  refine ((End.eigenspaces_iSupIndep f).disjoint_biSup_biSup (s := {α | ‖α‖ = r i})
    (t := {α | ‖α‖ ≠ r i}) disjoint_compl_right).mono_right ?_
  refine iSup₂_le fun j hj => iSup₂_le fun α hα => le_iSup₂_of_le α ?_ le_rfl
  exact fun h => hj (hr (hα.symm.trans h))
end GlobalTheory.WeilDeligne
