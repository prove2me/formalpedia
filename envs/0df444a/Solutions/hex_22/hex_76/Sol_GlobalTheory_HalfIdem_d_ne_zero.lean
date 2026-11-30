-- Prove2me | solution 1 for GlobalTheory.HalfIdem.d_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:19:28.755933+00:00
-- url     : https://prove2.me/submissions/09d1e459-b23a-4210-b082-bee303224b8b

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem
namespace GlobalTheory.HalfIdem
theorem _root_.solution (D : D7) : D.host.d ≠ 0 := D.host.hyp.2.1.pos.ne'
end GlobalTheory.HalfIdem
