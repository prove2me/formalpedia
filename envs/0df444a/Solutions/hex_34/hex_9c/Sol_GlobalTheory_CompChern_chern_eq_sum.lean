-- Prove2me | solution 1 for GlobalTheory.CompChern.chern_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:08:32.652156+00:00
-- url     : https://prove2.me/submissions/84e891e0-b57b-46cb-8675-471b01fbdc94

import Mathlib
import Definitions.hex_be.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLink
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousMemSpanLinearRoots
import Definitions.hex_06.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyHomog
import Theorems.hex_08.hex_fe.Thm_GlobalTheory_CompChern_interPoly_homog
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.GenDeg
noncomputable section
open GlobalTheory GlobalTheory.CompChern
open MvPolynomial
namespace GlobalTheory.CompChern
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → ∀ (D : D7) (O : GlobalTheory.Mean4O.Setup D) (Q : MvPolynomial (DV.Rt D.what₂.Tau O.N) ℝ),
    Q.IsHomogeneous (Formalism.DegreeFormula.dimFl D.what₂.Tau O.N) → ∑ c : O.s.Comp, (O.var c).interPoly
      (fun x : DV.Rt D.what₂.Tau O.N => GlobalTheory.ShFam.Pad.divOf (O.Φ.C c) (O.ex x)) Q = O.Y.chern Q := by
  intro hP D O Q hQ
  classical
  rw [Finset.sum_congr rfl fun c _ => interPoly_homog hP O c Q hQ, ← Finset.sum_mul]
  show _ = O.Y.vol * Formalism.L2.Geo.degFlL D.what₂.Tau O.N Q
  rfl
end GlobalTheory.CompChern
