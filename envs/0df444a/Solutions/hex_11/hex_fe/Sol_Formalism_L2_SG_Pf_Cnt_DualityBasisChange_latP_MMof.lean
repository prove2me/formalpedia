-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.latP_MMof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:59:42.758759+00:00
-- url     : https://prove2.me/submissions/ebe61a4e-df00-4ea6-8a9c-c4a43e73b707

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_ee.hex_6e.Thm_P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_localLattice_span__3378a59170dd
import Theorems.hex_bb.hex_17.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_localLattice_sup
import Theorems.hex_47.hex_f2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_latP_XS
import Theorems.hex_34.hex_1a.Thm_Formalism_L2_SG_Pf_Cnt_R3_MMof_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution (hA : ∀ p, Agree δ M p) (L : LocSp D M) (p : PlF D) {T T' : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') :
    lattice₂ L p (MMof D F0 F') = NG L p F0 F' ⊔ NX δ L p F0 ⊔ NX δ L p F'.fl := by
  have e1 : lattice₂ L p (MMg D F0 F') = NG L p F0 F' := by
    unfold MMg NG; exact localLattice_span₂ hA L p _
  have e2 : lattice₂ L p (XS D F0) = NX δ L p F0 := latP_XS hA L p F0
  have e3 : lattice₂ L p (XS D F'.fl) = NX δ L p F'.fl := latP_XS hA L p F'.fl
  rw [R3.MMof_eq, R3.BB, localLattice_sup, localLattice_sup]
  exact congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) e1 e2) e3
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
