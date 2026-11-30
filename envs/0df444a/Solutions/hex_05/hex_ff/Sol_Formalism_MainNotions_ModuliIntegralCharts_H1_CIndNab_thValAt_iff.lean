-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.CIndNab.thValAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:35:30.091832+00:00
-- url     : https://prove2.me/submissions/83e917f8-dde2-4840-a78c-f53bad486158

import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatIndep
import Definitions.hex_4f.hex_42.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndNab
import Theorems.hex_49.hex_21.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndNab_thExpr_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.CIndNab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.CIndNab
theorem _root_.solution (hU : ThExprUniqSt) [StarRing (𝓞 E)] (nab nab' : NabV Xo c) (h : IsNab Xo c nab)
    (h' : IsNab Xo c nab') {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {n : ℕ}
    (x : Fin n → Dw.La) (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F) (hP : P ∈ harmA c a n)
    (v : S) : ThValAt Xo c nab y x P v ↔ ThValAt Xo c nab' y x P v := by
  constructor
  · rintro ⟨S', i1, i2, φ, y', F, hff, hmap, hvt, hv⟩
    exact ⟨S', i1, i2, φ, y', F, hff, hmap, hvt, hv.trans (thExpr_eq Xo c hU nab nab' h h' y' a P hP F)⟩
  · rintro ⟨S', i1, i2, φ, y', F, hff, hmap, hvt, hv⟩
    exact ⟨S', i1, i2, φ, y', F, hff, hmap, hvt, hv.trans (thExpr_eq Xo c hU nab nab' h h' y' a P hP F).symm⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1.CIndNab
