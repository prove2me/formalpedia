-- Prove2me | solution 1 for CompanionTheory.Groth.assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:18:06.320644+00:00
-- url     : https://prove2.me/submissions/bf58dd43-a869-45ae-8486-3787a36f27a0

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeftStatement
import Definitions.hex_7f.hex_29.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MulClassBasisRight
import Theorems.hex_26.hex_22.Thm_CompanionTheory_Groth_GrothendieckAssociativity_class_of_chosen_rep
import Theorems.hex_0e.hex_eb.Thm_CompanionTheory_Groth_GrothendieckAssociativity_mulR_sg
import Theorems.hex_6c.hex_5b.Thm_CompanionTheory_Groth_GrothendieckAssociativity_assoc_gen
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_d2.hex_21.Thm_GlobalTheory_ProdReorder_eqv_refl
import Theorems.hex_af.hex_05.Thm_GlobalTheory_SmGL_IrrRep_hasFiniteLength
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8b.hex_15.Thm_P2M_GlobalTheory_SmGL_isSmooth_prod__6cb49fe9213d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GrothendieckAssociativity
variable (k)
namespace CompanionTheory.Groth
theorem _root_.solution (h : MulCls k) : Assoc k := by
  intro x y z
  have hxy : HasFiniteLength (prod₂ (IrrGL.rep x) (IrrGL.rep y)) :=
    (h x.1 y.1 _ _ (IrrGL.rep x) (IrrGL.rep y) x.2.rep.hasFiniteLength y.2.rep.hasFiniteLength
      x.2.rep.smooth y.2.rep.smooth).1
  have hyz : HasFiniteLength (prod₂ (IrrGL.rep y) (IrrGL.rep z)) :=
    (h y.1 z.1 _ _ (IrrGL.rep y) (IrrGL.rep z) y.2.rep.hasFiniteLength z.2.rep.hasFiniteLength
      y.2.rep.smooth z.2.rep.smooth).1
  have e1 : mulR (mulR (sg x) (sg y)) (sg z) = mulR (cl0 (prod₂ (IrrGL.rep x) (IrrGL.rep y))) (cl0 (IrrGL.rep z)) :=
    (congrArg (fun a => mulR a (sg z)) (mulR_sg x y)).trans
      (congrArg (mulR (cl0 (prod₂ (IrrGL.rep x) (IrrGL.rep y)))) (class_of_chosen_rep z).symm)
  have e2 : mulR (cl0 (prod₂ (IrrGL.rep x) (IrrGL.rep y))) (cl0 (IrrGL.rep z)) =
      mulR (cl0 (IrrGL.rep x)) (cl0 (prod₂ (IrrGL.rep y) (IrrGL.rep z))) :=
    assoc_gen h (IrrGL.rep x) (IrrGL.rep y) (IrrGL.rep z) (prod₂ (IrrGL.rep x) (IrrGL.rep y))
      (prod₂ (IrrGL.rep y) (IrrGL.rep z)) (eqv_refl _) (eqv_refl _) x.2.rep.smooth y.2.rep.smooth
      z.2.rep.smooth (isSmooth_prod₂ _ _) (isSmooth_prod₂ _ _) x.2.rep.hasFiniteLength
      z.2.rep.hasFiniteLength hxy hyz
  have e3 : mulR (cl0 (IrrGL.rep x)) (cl0 (prod₂ (IrrGL.rep y) (IrrGL.rep z))) = mulR (sg x) (mulR (sg y) (sg z)) :=
    (congrArg (fun a => mulR a (cl0 (prod₂ (IrrGL.rep y) (IrrGL.rep z)))) (class_of_chosen_rep x)).trans
      (congrArg (mulR (sg x)) (mulR_sg y z).symm)
  exact e1.trans (e2.trans e3)
end CompanionTheory.Groth
