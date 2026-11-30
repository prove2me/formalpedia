-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocIdx_A_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:55:02.848692+00:00
-- url     : https://prove2.me/submissions/aea5ee19-e0dc-490d-a51b-c3773984f350

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
import Theorems.hex_52.hex_d4.Thm_PI_MassDataKppVolLemmas_Bridge_tfHom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) (p : TypX X) :
    ∀ y ∈ (LocIdx_Asub X hb hK p : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)),
      y ∈ Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1 := by
  intro y hy
  have hy' : y ∈ (LevelSubgroupOfCharacter X hK).map ((piV X.B.I p.1).comp (tfHom X.B.I hb)) := hy
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy'
  have hKf : tf X.B.I hb x ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) :=
    (Bridge_mem_Kf_iff X.B.I hb x).2 (hL.2.1 x hx)
  have hv := (Subgroup.mem_iInf.1 hKf) p.1
  rw [MonoidHom.comp_apply, Bridge_tfHom_apply]
  exact hv
end PI.MassDataKppVolLemmas
