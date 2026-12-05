-- Prove2me | solution 1 for GlobalTheory.St.G.Proj.hE_z_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:31.961937+00:00
-- url     : https://prove2.me/submissions/32fdd6d2-1e75-4a9e-8b01-1d2c4e5159b2

import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryTransportsDiscriminantModule
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumns
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Proj
variable {D : D7} (X : HidaSetting D)
private theorem portHelper8aedd078694a : X.Lb ≤ (VS D).L0 := by
  rw [X.Lam_split]; exact le_sup_right.trans le_sup_left
end Proj
end Formalism.L2.SG.Pf.Level
end
end


section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
private theorem portHelper0eeda76547d6 (x : Fin X.B.I.n → X.B.I.E) : X.crd (toV X x) = x := by
  funext i
  simp only [HidaSetting.crd, crdOf, toV]
  rw [X.bas.repr_sum_self]
  simp
end Coord
end Formalism.L2.SG.Pf.Level
end
end


section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
private theorem portHelper1ccceddb3a0c (x y : Fin X.B.I.n → X.B.I.E) : X.ιE (hE X x y) = (VS D).hT (toV X x) (toV X y) := by
  have h := hform_crd X (toV X x) (toV X y)
  rw [Formalism.L2.SG.Pf.Level.portHelper0eeda76547d6, Formalism.L2.SG.Pf.Level.portHelper0eeda76547d6] at h
  exact h
end Coord
end Formalism.L2.SG.Pf.Level
end
end


section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Coord
variable {D : D7} (X : HidaSetting D)
private theorem portHelpere470cc0c7407 (v : (VS D).V) : toV X (X.crd v) = v := by
  simp [toV, HidaSetting.crd, crdOf, Module.Basis.sum_repr]
end Coord
end Formalism.L2.SG.Pf.Level
end
end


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

theorem solution {x : Fin X.B.I.n → X.B.I.E} (hx : x ∈ X.B.I.L) :
    hE X (X.zR u) x ∈ (algebraMap (𝓞 X.B.I.E) X.B.I.E).range := by
  have hv : toV X x ∈ (VS D).L0 := (X.L_eq x).1 hx
  have hz : X.zu u ∈ (VS D).L0 := Formalism.L2.SG.Pf.Level.portHelper8aedd078694a X (X.zu_Lb u)
  have hd : toV X x ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 := by
    rw [(VS D).baseLattice_isUnimodular]; exact hv
  have h2 : (VS D).hT (X.zu u) (toV X x) ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) :=
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hd (X.zu u)) hz
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 h2
  have e : hE X (X.zR u) x = X.ιE.symm ((VS D).hT (X.zu u) (toV X x)) := by
    rw [← Formalism.L2.SG.Pf.Level.portHelpere470cc0c7407 X (X.zu u), ← Formalism.L2.SG.Pf.Level.portHelper1ccceddb3a0c, RingEquiv.symm_apply_apply]
    rfl
  rw [e, ← hb]
  exact ⟨⟨_, (NumberField.RingOfIntegers.isIntegral_coe b).map
      (X.ιE.symm : D.host.E →+* X.B.I.E).toIntAlgHom⟩, rfl⟩
