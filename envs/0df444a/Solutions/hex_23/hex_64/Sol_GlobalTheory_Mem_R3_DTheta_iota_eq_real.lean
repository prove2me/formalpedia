-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.iota_eq_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:33.656581+00:00
-- url     : https://prove2.me/submissions/819cf0e9-163c-4ac9-b98a-8f985e585f57

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_51.hex_8a.Thm_GlobalTheory_Mem_R3_DTheta_iota_eq_gen
import Theorems.hex_df.hex_28.Thm_GlobalTheory_Mem_R3_DTheta_ioOK_of_chain
import Theorems.hex_de.hex_0d.Thm_GlobalTheory_Mem_R3_DTheta_hLev_of
import Theorems.hex_96.hex_0a.Thm_GlobalTheory_Mem_R3_DTheta_hLevX_of
import Theorems.hex_d7.hex_94.Thm_GlobalTheory_Mem_R3_DTheta_hE_of
import Theorems.hex_a0.hex_e0.Thm_GlobalTheory_Mem_R3_DTheta_thDn_eq_dnFrom
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m)
    (hTop : TopMultH R) (hch : R.IsChain) (hS : StepLev R F) (hT : TopLev R F) (hP : RowProj R F)
    {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (X : RowSide D EE) (b : Bool)
    (I : RowIds X (toChainReal R F tupT hm hTop) b) {n : ℕ} {bs : OrthonormalBasis (Fin n) ℂ EE}
    {ty : Fin n → D.what₂.FT} (hR : RowSideReal X (toChainReal R F tupT hm hTop) b I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (a : X.Amb μ) (y' : (R.HX (tupT μ)).H)
    (hu : (I.jX μ hμ ((X.multTop μ).symm a)).1 = R.cX.toMap R.prX ((R.HX (tupT μ)).e y')) :
    (I.jE (X.iota μ a)).1 = PiTensorProduct.lift (R.HE.e (R.Th (tupT μ) y')) := by
  obtain ⟨u, hu1⟩ : ∃ u : (toChainReal R F tupT hm hTop).CCX b μ, u.1 = (I.jX μ hμ ((X.multTop μ).symm a)).1 :=
    ⟨⟨_, hR.lvlX μ hμ (I.jX μ hμ ((X.multTop μ).symm a)).2⟩, rfl⟩
  have key := iota_eq_gen X (toChainReal R F tupT hm hTop) b I hR μ hμ (ioOK_of_chain R F tupT hm hTop hch b μ) hm
    (hLev_of R F tupT hm hTop hS b μ) (hLevX_of R F tupT hm hTop hT b μ) (goodProjectorSmallestSpaceForms R) (hE_of R F tupT hm hTop hP b μ)
    a u hu1.symm
  refine key.trans ?_
  rw [hch.Th (tupT μ) y', thDn_eq_dnFrom R F tupT hm hTop b μ u y' (hu1.trans hu)]
  rfl
end GlobalTheory.Mem.R3.DTheta
