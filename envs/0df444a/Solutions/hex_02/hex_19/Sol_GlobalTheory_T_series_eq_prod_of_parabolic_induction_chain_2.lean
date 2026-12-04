-- Prove2me | solution 2 for GlobalTheory.T.series_eq_prod_of_parabolic_induction_chain
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:02:54.978622+00:00
-- url     : https://prove2.me/submissions/71f78ac7-7e0e-454a-b781-013b3901b5ed

import Mathlib
import Definitions.hex_89.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChain
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChainStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5a.hex_b6.Thm_GlobalTheory_SerSys_has_prod_of_inInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (g : ℕ) [Fact g.Prime] (S : Sys g) (π : GLRep g) (L : List (GLRep g)), InInd π L → ∀ F, Has S π.2.ρ F → ∃ fs : List (ZMod g)[X], List.Forall₂ (fun (ρ : GLRep g) f => Has S ρ.2.ρ f) L fs ∧ F = fs.prod := by
  first | exact @GlobalTheory.SerSys.has_prod_of_inInd | (intros; apply GlobalTheory.SerSys.has_prod_of_inInd <;> all_goals assumption)
