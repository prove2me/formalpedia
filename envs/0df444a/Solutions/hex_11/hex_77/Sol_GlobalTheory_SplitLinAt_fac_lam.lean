-- Prove2me | solution 1 for GlobalTheory.SplitLinAt.fac_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:38:02.259768+00:00
-- url     : https://prove2.me/submissions/b4c3bf0f-281a-45f3-b478-fae8114b451b

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceSectionAddComplementMul
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_ea.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLinearLawHalfVacuumStatement
import Definitions.hex_59.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSplitPlaceSchroedingerModelStatement
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatHalfSplitDatumCompletedLatticeStatement
import Definitions.hex_8d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilHomActionFixOfTrivialAtSplitPlaceStatement
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalCharacterIsUnramifiedOfHeckeUnramStatement
import Definitions.hex_68.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLinearModelLatticeVacuumBase
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1a.hex_a0.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_inv_apply
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ba.hex_d3.Thm_GlobalTheory_SplitLinAt_lam_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinAt
open GlobalTheory.SplitLinear
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.SplitLinAt
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : SplitPt D k) (χS χT : (AE D)ˣ →* Circle) (a b : kˣ) :
    GlobalTheory.SplitLinear.fac S T χS χT (idl p a) (idl p b) =
      ((lam p χT⁻¹ ((T.rank : ℝ) / 2) a : ℂˣ) : ℂ) * ((lam p χS (-(S.rank : ℝ) / 2) b : ℂˣ) : ℂ) := by
  rw [lam_val, lam_val, GlobalTheory.SplitLinear.fac, splitFacO, GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.modFac, MonoidHom.inv_apply, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Complex.ofReal_mul]
  ring
end GlobalTheory.SplitLinAt
