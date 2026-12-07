-- Prove2me | solution 1 for GlobalTheory.T.symplectic_invariant_hermitian_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:43:33.86897+00:00
-- url     : https://prove2.me/submissions/5b565c60-c76c-4954-81ae-f98712d3a002

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunction
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_fa.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunctionStatement
import Theorems.hex_6c.hex_a5.Thm_GlobalTheory_InvHermSiegel_invHermFun_eq_const_and_smul_sdens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (F : symMat g → symMat g → Ext (1 + 1)), IsHermFun g F → (∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, IsInvFun F γ) → ∃ t l : ℝ, ∀ s ∈ siegel g, ∀ v : symMat g, F s v ∅ = t ∧ F s v Finset.univ = Complex.I * (l * sdens (tauU s) (tauU v) : ℝ) := by
  first | exact @GlobalTheory.InvHermSiegel.invHermFun_eq_const_and_smul_sdens | exact GlobalTheory.InvHermSiegel.invHermFun_eq_const_and_smul_sdens | (intros; apply GlobalTheory.InvHermSiegel.invHermFun_eq_const_and_smul_sdens <;> assumption)
end _root_.GlobalTheory.T
