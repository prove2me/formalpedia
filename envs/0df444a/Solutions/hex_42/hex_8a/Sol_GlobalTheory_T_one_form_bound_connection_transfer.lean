-- Prove2me | solution 1 for GlobalTheory.T.one_form_bound_connection_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:41:13.178739+00:00
-- url     : https://prove2.me/submissions/aff5a7c3-1cde-4996-8974-c5f7ff22c67e

import Mathlib
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransferStatement
import Theorems.hex_83.hex_14.Thm_GlobalTheory_CurvInterp_dualRev_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e q : ℕ) (U : Set (Fin e → ℂ)) (H : (Fin e → ℂ) → Matrix (Fin q) (Fin q) ℂ), GlobalTheory.HermFrame.IsPosFrame U H → GlobalTheory.HermFrame.IsPosFrame U (fun z => dualRev (H z)) ∧ (∀ (G : (Fin e → ℂ) → Matrix (Fin e) (Fin e) ℂ) (C : ℝ), GlobalTheory.HermFrame.OneFormBound U (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ)) G (GlobalTheory.HermFrame.conn H) C → GlobalTheory.HermFrame.OneFormBound U (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ)) G (GlobalTheory.HermFrame.conn fun z => dualRev (H z)) C) ∧ (∀ (G : (Fin e → ℂ) → Matrix (Fin e) (Fin e) ℂ) (C : ℝ), GlobalTheory.HermFrame.TwoFormBound U H G (GlobalTheory.HermFrame.curv H) C → GlobalTheory.HermFrame.TwoFormBound U (fun z => dualRev (H z)) G (GlobalTheory.HermFrame.curv fun z => dualRev (H z)) C) ∧ ∀ (H₀ : (Fin e → ℂ) → Matrix (Fin q) (Fin q) ℂ) (r : (Fin e → ℂ) → ℝ) (C : ℝ), (∀ z ∈ U, (H₀ z).PosDef) → (∀ z ∈ U, 0 < r z) → GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.PowComparable U r C H₀ H → GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.PowComparable U r C (fun z => dualRev (H₀ z)) (fun z => dualRev (H z)) := by
  first | exact @GlobalTheory.CurvInterp.dualRev_bounds | exact GlobalTheory.CurvInterp.dualRev_bounds | (intros; apply GlobalTheory.CurvInterp.dualRev_bounds <;> assumption)
end _root_.GlobalTheory.T
