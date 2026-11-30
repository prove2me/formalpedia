-- Prove2me | solution 1 for GlobalTheory.ConvDeriv.hasDerivAt_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:54.548125+00:00
-- url     : https://prove2.me/submissions/f5518185-dd20-4029-8c2f-f13d7c752181

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.ConvDeriv
theorem _root_.solution {c : ℝ → G} (ha : ∀ a b, c (a + b) = c a * c b) {ψ ψ' : G → ℂ}
    (hd : ∀ y, HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' y) 0) (y : G) (s : ℝ) :
    HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' ((c s)⁻¹ * y)) s := by
  have h0' : HasDerivAt (fun t => ψ ((c t)⁻¹ * ((c s)⁻¹ * y))) (ψ' ((c s)⁻¹ * y)) (s - s) := by
    rw [sub_self]
    exact hd _
  have hfun : (fun t => ψ ((c t)⁻¹ * y)) = fun t => ψ ((c (t - s))⁻¹ * ((c s)⁻¹ * y)) := by
    funext t
    have e : c t = c s * c (t - s) := by
      rw [← ha]
      congr 1
      ring
    rw [e, _root_.mul_inv_rev, mul_assoc]
  rw [hfun]
  exact h0'.comp_sub_const s s
end GlobalTheory.ConvDeriv
