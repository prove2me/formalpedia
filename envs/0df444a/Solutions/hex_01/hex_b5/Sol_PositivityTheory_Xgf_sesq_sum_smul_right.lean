-- Prove2me | solution 1 for PositivityTheory.Xgf.sesq_sum_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:28:37.895355+00:00
-- url     : https://prove2.me/submissions/ece57f5c-a0b6-4fb8-b57a-5d502e65c0bb

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_6c.hex_72.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsNsmulMemSpanFullFamily
import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
import Theorems.hex_92.hex_0e.Thm_P2M_PositivityTheory_Xgf_sesq_zero_right__5966e519f1c1
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_06.hex_e5.Thm_GlobalTheory_T_sesq_sesquilinear_skew_hermitian
import Theorems.hex_1e.hex_bc.Thm_PositivityTheory_Xgf_sesq_sesquilinear_skew_hermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
namespace PositivityTheory.Xgf
theorem _root_.solution {I : Type} [Fintype I] (c : I → 𝓞 E) (e : I → D.La) (x : D.La) :
    sesq D x (∑ i, c i • e i) = ∑ i, IsCMField.complexConj E (c i : E) * sesq D x (e i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [sesq_zero_right']
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, (GlobalTheory.T.sesq_sesquilinear_skew_hermitian E H D).2.2.1, (GlobalTheory.T.sesq_sesquilinear_skew_hermitian E H D).2.2.2.2.1, ih]
end PositivityTheory.Xgf
