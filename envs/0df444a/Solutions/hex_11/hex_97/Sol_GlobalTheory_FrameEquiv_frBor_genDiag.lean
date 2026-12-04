-- Prove2me | solution 1 for GlobalTheory.FrameEquiv.frBor_genDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:31.671266+00:00
-- url     : https://prove2.me/submissions/9d39000f-9c5b-4e1d-8b11-35d6e35dd79f

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndComp
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_ef.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_VtFrRdA
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvREqOfReadsSmul
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_Frames_frChg_refl_and_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameEquiv
namespace GlobalTheory.FrameEquiv
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H}
    {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) (s' : LB.Sec (PPx y.x)) (hs' : GlobalTheory.Frames.SecGen y.x s') (a : Sˣ)
    (h : ∀ i, s'.f i = scal y.x (a : S) i * y.s.f i) :
    FrBor (GlobalTheory.IndefiniteRowSideFullHecke.GeneralDiagonalMatrix.genDiag Dw a) y { y with s := s', gen := hs' } := by
  refine ⟨rfl, fun τ i => ⟨(1 : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) i, Matrix.one_apply_eq i,
    fun j hij => Matrix.one_apply_ne hij.ne, (GlobalTheory.Frames.frChg_refl_and_comp E H Dw l Xo c S y y y).1.2.1 τ i⟩,
    𝟙 _, Category.id_comp _, Category.id_comp _, fun i hi => ?_⟩
  refine Eq.trans ?_ (h i).symm
  exact congrArg (fun m => CommRingCat.Hom.hom m (scal y.x (a : S) i * y.s.f i))
    ((Gx y.x).presheaf.map_id (Opposite.op ((PPx y.x).U i)))
end GlobalTheory.FrameEquiv
