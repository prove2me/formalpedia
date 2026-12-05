-- Prove2me | solution 1 for GlobalTheory.SplitIndexLocal.coordB_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:42:04.868185+00:00
-- url     : https://prove2.me/submissions/7c2cc084-d774-449a-aa77-c3fe02941a04

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_18.hex_92.Thm_GlobalTheory_SplitHecke_Stab_dual_move
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
open GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v} {W : HSp D}
  {β : GL (Fin W.rank) (Fv D.host.F v)}
theorem solution (g' : GA D W) (y : Fin W.rank → AE D) :
    coordB W π β (mt W g' *ᵥ y) = coordB W π β y ᵥ* (rho W π β g'⁻¹).1 := by
  have h := dual_move (cA D) π (W.gram.map (incA D)) (mt W g') (mt W g'⁻¹) β (gram_mul_inv W g') y
  rw [rho_val]
  exact h
