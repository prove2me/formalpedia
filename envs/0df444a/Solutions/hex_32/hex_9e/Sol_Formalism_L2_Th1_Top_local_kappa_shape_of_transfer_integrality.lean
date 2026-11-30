-- Prove2me | solution 1 for Formalism.L2.Th1.Top.local_kappa_shape_of_transfer_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:03.608691+00:00
-- url     : https://prove2.me/submissions/5557a801-6bff-4ddb-b178-ce899568b4b2

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_f1.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OrthogonalShapeOneLetter
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_4a.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaKappaShapeOfTransferIntegrality
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_de.hex_2c.Thm_Formalism_L2_Th1_H_quadraticSemicharacters_fact
import Theorems.hex_36.hex_b1.Thm_Formalism_L2_Th1_Top_ConjugatePartitionShape_cc_ph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4
  LocalStandard KappaExists TransInt)
open AlgebraicValuationTrichotomy
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hT : TransIntLT) : uniformGaussModelConditionReformulated₂ := by
  intro l _ hl L ι g2 g3 ε s2 hN hg2 hg3 hD hε hθ ω₀ hω hω2 n _ _ h Λ α β g hS hidx e he θ hθ' htens
    t N hN0 hlN ht σ γ B' hF
  exact Formalism.L2.Th1.H.quadraticSemicharacters_fact l L ι ω₀ _ _ (phL l g2 g3 s2 ε)
    (Formalism.L2.Th1.D.BrC.logPair (K := ℂ_[l]) (show 2 ≤ l by omega))
    (ConjugatePartitionShape.cc_ph l (by omega) g2 g3 s2 ε)
    (hT l hl L ι g2 g3 ε s2 hN hg2 hg3 hD hε hθ ω₀ hω hω2) n h Λ α β g hS hidx e he θ hθ' htens
    t N hN0 hlN ht (MaximalUnramifiedExtension l) (MaximalUnramifiedExtension l).subtype γ B' hF.2
end Formalism.L2.Th1.Top
