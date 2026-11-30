-- Prove2me | solution 1 for GlobalTheory.FockCompare.SymplVal.valTau_sympl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:03.254845+00:00
-- url     : https://prove2.me/submissions/b6e4f2d4-c5b8-41d7-a8a8-b60bf9a42ef7

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Theorems.hex_9a.hex_6b.Thm_GlobalTheory_FockCompare_SymplVal_trace_AE
import Theorems.hex_de.hex_85.Thm_GlobalTheory_FockCompare_SymplVal_comp_hHom
import Theorems.hex_c2.hex_9f.Thm_GlobalTheory_FockCompare_comp_cA
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FockCompare_comp_incA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.SymplVal
namespace GlobalTheory.FockCompare.SymplVal
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V W : HSp D) (τ : D.what₂.Tau) (x y : WA V W),
    valTau θ τ (sympl V W x y) = symplC V W τ (wAt θ V W τ x) (wAt θ V W τ y) := by
  intro D θ hθ V W τ x y
  unfold valTau sympl symplC
  rw [trace_AE, RingHom.map_add, RingHom.map_add, comp_cA hθ, RingHom.map_mul, RingHom.map_mul, comp_incA hθ,
    comp_hHom hθ, Complex.add_re, Complex.conj_re, two_mul]
end GlobalTheory.FockCompare.SymplVal
