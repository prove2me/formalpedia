-- Prove2me | solution 1 for UpperTheory.V.Cj.H.hdHd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:00:57.370399+00:00
-- url     : https://prove2.me/submissions/d4d5cc74-941a-4891-a918-a59dc8589e73

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_fe.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_HdFacts
import Definitions.hex_86.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_HdHd
import Theorems.hex_ca.hex_6d.Thm_UpperTheory_V_Cj_A_hdFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
namespace UpperTheory.V.Cj.H
theorem _root_.solution :
    UpperTheory.V.Cj.H.HdHd := by
  intro Γ M _ _ _ ρ k b hb
  refine ⟨?_, fun x _ => UpperTheory.V.Cj.A.hdFacts.1 Γ M b x⟩
  exact UpperTheory.V.Cj.A.hdFacts.2.2.2.2.2 Γ Γ M ρ k b hb
end UpperTheory.V.Cj.H
