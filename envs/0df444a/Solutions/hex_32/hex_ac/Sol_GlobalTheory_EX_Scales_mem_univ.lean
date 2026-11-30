-- Prove2me | solution 1 for GlobalTheory.EX.Scales.mem_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:00.609262+00:00
-- url     : https://prove2.me/submissions/bad1a925-6de1-4d85-b4a5-c8fc97d178bd

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions
open GlobalTheory.EX.Scales
variable {la : ℝ}
namespace GlobalTheory.EX.Scales
theorem _root_.solution {J : ℝ} {hJ : 1 ≤ J} {s : Scale} : (univ la J hJ).Mem s ↔ s.J = J :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
end GlobalTheory.EX.Scales
