-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerMove.FormsMove.coord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:17:06.727614+00:00
-- url     : https://prove2.me/submissions/04dd26b7-f2e5-4f2a-b312-90589f7c8fd9

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_74.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesRationalFormsCorrespondCoordinatewisStatement
import Definitions.hex_10.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesSupLatticeMemIffCoordinateImageStatement
import Definitions.hex_a5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCorrespondingFormsSameAdelicFunctionStatement
import Definitions.hex_6f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesGeometricActionsCorrespondStatement
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFiniteGroupCharactersCorrespondStatement
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalFormsLinkedConstructionStatesIdentified
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_3e.hex_8f.Thm_GlobalTheory_Mem_R3_Rw_ExtN_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove GlobalTheory.HeightCounting.SerMove.FormsMove
namespace GlobalTheory.HeightCounting.SerMove.FormsMove
theorem _root_.solution {L L' F F' : Type} [Field L] [Field L'] [Field F] [Field F'] [Algebra F L] [Algebra F' L'] (ι : L →+* L')
    {n n' : ℕ} (hn : n = n') {W : Submodule F (Fin n → L)} {W' : Submodule F' (Fin n' → L')} (φ : W → W')
    (hφ : ∀ (y : W) (k : Fin n) (k' : Fin n'), (k : ℕ) = k' → (φ y).1 k' = ι (y.1 k)) {c : F} {c' : F'}
    (hc : algebraMap F' L' c' = ι (algebraMap F L c)) (y : W) : φ (c • y) = c' • φ y := by
  subst hn
  refine Subtype.ext (funext fun k => ?_)
  rw [hφ _ k k rfl]
  change ι (c • y.1 k) = c' • (φ y).1 k
  rw [hφ _ k k rfl, Algebra.smul_def, Algebra.smul_def, map_mul, hc]
end GlobalTheory.HeightCounting.SerMove.FormsMove
