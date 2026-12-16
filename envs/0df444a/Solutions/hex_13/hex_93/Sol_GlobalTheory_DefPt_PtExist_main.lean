-- Prove2me | solution 1 for GlobalTheory.DefPt.PtExist.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:44.647965+00:00
-- url     : https://prove2.me/submissions/b1178325-38ff-415f-9630-df66386877b8

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_da.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FiniteNotLocFrOne
import Definitions.hex_0d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDefiniteRationalPointDataComponent
import Theorems.hex_d5.hex_42.Thm_GlobalTheory_DefPt_Model_nonempty_ptData_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.PtExist
namespace GlobalTheory.DefPt.PtExist
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (ξ : ℝ), DefCase U ξ → ∀ Z : Comp Xo c, Nonempty (PtData Z) :=
  GlobalTheory.DefPt.Model.nonempty_ptData_all
end GlobalTheory.DefPt.PtExist
