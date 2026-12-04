-- Prove2me | solution 1 for Formalism.L2.SG.LoopTerm.sinf_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:18.982185+00:00
-- url     : https://prove2.me/submissions/9d07674f-813b-402f-b170-daab6da161fa

import Mathlib
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Definitions.hex_f6.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOfInhab
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_5f.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittExistsHolds
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_9c.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormRepX
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_SG_Pf_Sinf_conj_ninf
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Set
variable {D : D7} {X : HidaSetting D} {Y : Full X}
namespace Formalism.L2.SG.LoopTerm
theorem _root_.solution {u : D.what₂.Word} {a : X.B.I.Ginf} (ha : a ∈ X.SinfU u) {n : X.B.I.Ginf} (hn : n ∈ X.NinfU u) :
    a * n * a⁻¹ ∈ X.NinfU u := by
  obtain ⟨h, hh, n0, hn0, rfl⟩ := Formalism.L2.SG.Pf.Sinf.levi X u ha
  let hS := Formalism.L2.SG.Pf.NinfSub (I := X.B.I) X.eR (X.zR u)
  have h1 : n0 * n * n0⁻¹ ∈ X.NinfU u :=
    hS.mul_mem (hS.mul_mem (show n0 ∈ hS from hn0) (show n ∈ hS from hn)) (hS.inv_mem (show n0 ∈ hS from hn0))
  have h2 := Formalism.L2.SG.Pf.Sinf.conj_ninf X u hh h1
  have e : h * n0 * n * (h * n0)⁻¹ = h * (n0 * n * n0⁻¹) * h⁻¹ := by group
  rw [e]
  exact h2
end Formalism.L2.SG.LoopTerm
