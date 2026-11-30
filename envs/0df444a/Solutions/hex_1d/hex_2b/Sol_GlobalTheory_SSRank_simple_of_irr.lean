-- Prove2me | solution 1 for GlobalTheory.SSRank.simple_of_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:46:30.660051+00:00
-- url     : https://prove2.me/submissions/a08c51ea-2443-4be8-851c-769fbac57d22

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_eb.hex_38.Thm_GlobalTheory_SSRank_glRep_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
namespace GlobalTheory.SSRank
theorem _root_.solution {m : ℕ} (ρ : Γ →* GL (Fin m) K) (h : IsIrrSub ρ ⊤) :
    IsSimpleModule (MonoidAlgebra K Γ) (glRep ρ).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => h.1 ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact (congrArg Subrepresentation.toSubmodule hbt).symm
  · rcases h.2.2 W.toSubmodule le_top (fun g v hv => by
        rw [← glRep_app]; exact W.apply_mem_toSubmodule g hv) with h0 | h0
    · exact Or.inl (Subrepresentation.toSubmodule_injective h0)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h0)
end GlobalTheory.SSRank
