-- Prove2me | solution 1 for GlobalTheory.TraceSemisimple.mem_spanAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:23:46.960856+00:00
-- url     : https://prove2.me/submissions/1dd2bee5-eaae-4967-91e2-55c93de5897e

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory GlobalTheory.TraceSemisimple
namespace GlobalTheory.TraceSemisimple
theorem _root_.solution {Γ K : Type} [Group Γ] [Field K] {a : ℕ} (ρ : Γ →* GL (Fin a) K)
    (x : Matrix (Fin a) (Fin a) K) :
    x ∈ spanAlg ρ ↔ x ∈ Submodule.span K
      (Set.range fun g => ((ρ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) := Iff.rfl
end GlobalTheory.TraceSemisimple
