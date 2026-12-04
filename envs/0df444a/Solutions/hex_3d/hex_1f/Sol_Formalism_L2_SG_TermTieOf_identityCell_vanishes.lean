-- Prove2me | solution 1 for Formalism.L2.SG.TermTieOf.identityCell_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:18:46.677576+00:00
-- url     : https://prove2.me/submissions/0792508a-7772-4918-8429-556298680282

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Theorems.hex_12.hex_29.Thm_Formalism_L2_SG_TermTieOf_eqIff_base
import Theorems.hex_45.hex_ef.Thm_Formalism_L2_SG_TermTieOf_gval_of_isIdF
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fa.hex_2a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_dl_eq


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X}
namespace Formalism.L2.SG.TermTieOf
theorem _root_.solution (u u' : D.what₂.Word) : IdentityCellVanishes Y u u' := by
  unfold IdentityCellVanishes
  intro t ht
  obtain ⟨F', ⟨h, hm⟩, hid⟩ := ht
  have hr : TermDef.Rel t.lam (lf D (X.Fu u)) (TermDef.PD D t.lam (lf D (X.Fu u)) u') ⟨F', h⟩ (Quot.out t.cls) :=
    (eqIff_base (u' := u') t.lam t.mem _ _).1 (hm.trans (Quot.out_eq t.cls).symm)
  have h0 := gval_of_isIdF (star_natCast _) t.lam (lf D (X.Fu u)) F' hid
  have e : ∀ l, Formalism.MainNotions.S.Dl (X.Fu u) (Quot.out t.cls).1.fl l = Formalism.MainNotions.S.Dl (X.Fu u) F'.fl l :=
    PI.TermAttrConst.UnitaryGroupMassFormula.dl_eq _ hr
  refine Eq.trans ?_ h0
  show Formalism.MainNotions.S.Gflag (X.Fu u) (Quot.out t.cls).1.fl = Formalism.MainNotions.S.Gflag (X.Fu u) F'.fl
  unfold Formalism.MainNotions.S.Gflag
  rw [e, e]
end Formalism.L2.SG.TermTieOf
