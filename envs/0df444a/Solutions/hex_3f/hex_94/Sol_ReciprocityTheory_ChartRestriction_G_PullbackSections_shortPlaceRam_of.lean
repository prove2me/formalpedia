-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.shortPlaceRam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:55:35.982424+00:00
-- url     : https://prove2.me/submissions/04138bba-9711-425c-9dde-c641774ef6c5

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Theorems.hex_ff.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_shortValRam_of
import Theorems.hex_60.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_levOK_adapt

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hN : ShortFreeNSt) (hV : ShortValChartSt) (hCR : ChartValueRamifiedAnyLevel)
    (D : D7) (hOff : PdOffRamD D) (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (g : T.toTop.R j)
    (hg : g ∈ T.toTop.sh j w) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.toTop.PtA j la) (p : ℕ)
    (hp : p ∈ ({2, D.host.q, D.host.d} : Finset ℕ)) (hpl : (p : 𝓞 T.Q.c.F) ∈ la.asIdeal) :
    (((-(((vLa la (p : T.Q.c.F) : ℤ) : ℝ) * vdP D p * (Formalism.MainNotions.WeightAlgebra.DF w : ℝ) / 2)) : ℝ) : EReal) ≤ vAtV y g := by
  obtain ⟨hsec, Λ, N, x0, P, hU, hTb, hTl, hLev, hAdm, hP, hR⟩ := hg
  obtain ⟨Tc, io, e, ho, yI, hy, eta, heta, hq⟩ := y.2
  have hv : vAtV y g = nval Tc.V e (evI yI g) := by
    show y.1.1 g = _
    rw [hq]
    rfl
  rw [hv]
  obtain ⟨N', hLev', hN', hA⟩ := levOK_adapt hOff T hF j hj Λ N hTb hLev la p hp hpl
  exact shortValRam_of hV hCR D T hF j hj w g Λ N' x0 P hsec hU hTb hTl hLev' hAdm hP
    (hN D T hF j hj w.n (wtA w) Λ N N' x0 P g hU hTb hP hLev hLev' hR) Tc io yI e la ho hy p hp hpl hN' hA
end ReciprocityTheory.ChartRestriction.G.PullbackSections
