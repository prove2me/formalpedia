-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.KExpCut.summable_blk_of_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:46:13.864023+00:00
-- url     : https://prove2.me/submissions/cdf15f4d-818e-4383-8ef7-6af363080c3e

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Theorems.hex_53.hex_fd.Thm_Formalism_L2_SG_TermOp_KExpCut_norm_le_blkOp
import Theorems.hex_8a.hex_9e.Thm_Formalism_L2_SG_TermOp_KExpCut_exists_norm_le_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
namespace Formalism.L2.SG.TermOp.KExpCut
theorem _root_.solution (hA : AbsConvT F0 F0' TR cs cs' FdN FdN') (ρ : cs.Cl) (ρ' : cs'.Cl) :
    Summable (fun t : GTerm X u u' F0 F0' what₂ rows' => blk cs cs' FdN FdN' t ρ ρ') := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_hs (V := CM cs) (V' := CM cs')
  refine Summable.of_norm_bounded (g := fun t => C * ‖op cs cs' FdN FdN' t‖) (hA.1.mul_left C) (fun t => ?_)
  calc ‖blk cs cs' FdN FdN' t ρ ρ'‖ ≤ ‖blkOp (blk cs cs' FdN FdN' t)‖ := norm_le_blkOp _ _ _
    _ = ‖aTerm cs cs' FdN FdN' t‖ := rfl
    _ ≤ C * ‖op cs cs' FdN FdN' t‖ := hb _
end Formalism.L2.SG.TermOp.KExpCut
