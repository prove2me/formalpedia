-- Prove2me | solution 1 for GlobalTheory.LvT.Built.TrueLaws.moveStep_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:52:13.322088+00:00
-- url     : https://prove2.me/submissions/2b4e0027-defb-4cb8-a3f2-534ae82d0787

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_74.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStepOfFamily
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLawsStatement
import Definitions.hex_5d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZeroStatement
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMomentsStatement
import Definitions.hex_a8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylModuleSimpleClosedLowestAlcoveStatement
import Definitions.hex_f1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundConjugatePrimePlacesStatement
import Definitions.hex_2a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlacesStatement
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelEqPointKernelAtRepresentativesStatement
import Definitions.hex_67.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChains
import Theorems.hex_a4.hex_e9.Thm_GlobalTheory_KerT_hyp_of_colIn
import Theorems.hex_a5.hex_88.Thm_GlobalTheory_KerT_jetsAll_of_colIn
import Theorems.hex_92.hex_a8.Thm_GlobalTheory_Mem_Col2_AmbIn_amb_eq_ambOf
import Theorems.hex_91.hex_32.Thm_GlobalTheory_T_normalisedFamily_satisfies_equivarianceLaws
import Theorems.hex_36.hex_84.Thm_GlobalTheory_T_normalisedThetaFamily_vectors_lattices_thetaZero
import Theorems.hex_8e.hex_14.Thm_GlobalTheory_ThetaMove_moveStep_of_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.Built.TrueLaws
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word)
    (a : I.ι) {i : ℕ} (hi : i < B.R.m) :
    GlobalTheory.KerT.MoveStep (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u i (i + 1) := by
  have hH := GlobalTheory.KerT.hyp_of_colIn B (I.cols l) Z.W Z.V Z.S Z.N Z.G I h a u
  have hJa := GlobalTheory.KerT.jetsAll_of_colIn B (I.cols l) Z.W Z.V Z.S Z.N Z.G I h hJ a u hi
  obtain ⟨-, -, hcc, hδ, hχ, -⟩ := hH.ana
  have hEq := GlobalTheory.T.normalisedFamily_satisfies_equivarianceLaws _ _ _ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi hcc hδ hχ
  obtain ⟨-, hLat, hTh⟩ := GlobalTheory.T.normalisedThetaFamily_vectors_lattices_thetaZero _ _ _ (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi hcc hδ hχ
  have hM := GlobalTheory.ThetaMove.moveStep_of_family I.dat _ (seamOf B (I.cols l) Z.W Z.V Z.S Z.N Z.G) ⊤ I.J.δ
    (I.J.toRec B (I.cols l) Z.W Z.V Z.S Z.N Z.G) I.chi I.J.cD I.sel I.S (I.tup a) (I.cst a) u i hi hH hEq hLat
    (fun a b _ _ => hTh a b) hJa
  rw [← AmbIn.amb_eq_ambOf] at hM
  exact hM
end GlobalTheory.LvT.Built.TrueLaws
