-- Prove2me | solution 1 for P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:47:10.855688+00:00
-- url     : https://prove2.me/submissions/3c95b4b3-7653-4af0-8088-8da0a30d7c9e

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {l : ℕ} [Fact l.Prime] {L : Loc}
open UpperTheory.V.Pa.Lim
variable {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)
namespace UpperTheory.V.Pa.Lim
theorem _root_.solution : Function.Surjective Λ.πo0 := fun g => by
  obtain ⟨a, ha⟩ := Λ.πo_surj g
  exact ⟨⟨a, show Λ.G.η (Λ.πo a) = 1 by rw [ha]; exact g.2⟩, Subtype.ext ha⟩
end UpperTheory.V.Pa.Lim
