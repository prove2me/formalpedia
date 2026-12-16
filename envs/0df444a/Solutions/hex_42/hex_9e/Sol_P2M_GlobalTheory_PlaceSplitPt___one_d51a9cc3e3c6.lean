-- Prove2me | solution 1 for P2M_GlobalTheory_PlaceSplitPt___one_d51a9cc3e3c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:56.893927+00:00
-- url     : https://prove2.me/submissions/b126bf73-545f-4ad5-93f5-fb815baf5bf5

import Mathlib
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_WeightedNormColumns
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_07.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjective
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLaws
import Definitions.hex_4c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompIncAAlgebraMap
import Definitions.hex_b6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegerIffOfEquiv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PlaceSplitPt
open GlobalTheory.FinPl GlobalTheory.FinPl.SplitPoint GlobalTheory.IdemModTwo GlobalTheory.SplitIdem GlobalTheory.SplitChart GlobalTheory.SplitHecke GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PlaceSplitPt
theorem _root_.solution (p : Place D k) : p.ι 1 = p.e := by rw [← p.π.map_one, p.ι_π, mul_one]
end GlobalTheory.PlaceSplitPt
