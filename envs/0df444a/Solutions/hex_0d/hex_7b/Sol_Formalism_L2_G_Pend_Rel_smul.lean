-- Prove2me | solution 1 for Formalism.L2.G.Pend.Rel_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:27.823715+00:00
-- url     : https://prove2.me/submissions/9b975d52-b7eb-4798-994b-ee9803553d24

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Theorems.hex_e2.hex_2f.Thm_Formalism_MainNotions_G_LatticeSystems_nt_edge_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
open Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P) (v : Fin P.nV) (i : ℕ)
namespace Formalism.L2.G.Pend
theorem _root_.solution (γ : C.Γ) (L L1 : P.Tup) (h : Rel v i L L1) : Rel v i (C.smul γ L) (C.smul γ L1) := by
  refine ⟨nt_edge_map p (P.n' v) i (C.act v γ) (L v) (L1 v) h.1, fun u hu => ?_⟩
  show (L u).map _ = (L1 u).map _
  rw [h.2 u hu]
end Formalism.L2.G.Pend
