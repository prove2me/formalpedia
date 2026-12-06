-- Prove2me | solution 2 for GlobalTheory.St.G.Proj.hE_z_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:44:35.591504+00:00
-- url     : https://prove2.me/submissions/857c744f-e8ec-4306-b433-752f5a49ff24

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumns
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Proj
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.St.G.Proj
theorem _root_.solution {x : Fin X.B.I.n → X.B.I.E} (hx : x ∈ X.B.I.L) :
    hE X (X.zR u) x ∈ (algebraMap (𝓞 X.B.I.E) X.B.I.E).range := by
  have hv : toV X x ∈ (VS D).L0 := (X.L_eq x).1 hx
  have hz : X.zu u ∈ (VS D).L0 := Lb_le X (X.zu_Lb u)
  have hd : toV X x ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 := by
    rw [(VS D).baseLattice_isUnimodular]; exact hv
  have h2 : (VS D).hT (X.zu u) (toV X x) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) :=
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hd (X.zu u)) hz
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 h2
  have e : hE X (X.zR u) x = X.ιE.symm ((VS D).hT (X.zu u) (toV X x)) := by
    rw [← toV_crd X (X.zu u), ← iota_hE, RingEquiv.symm_apply_apply]
    rfl
  rw [e, ← hb]
  exact ⟨⟨_, (NumberField.RingOfIntegers.isIntegral_coe b).map
      (X.ιE.symm : D.host.E →+* X.B.I.E).toIntAlgHom⟩, rfl⟩
end GlobalTheory.St.G.Proj
