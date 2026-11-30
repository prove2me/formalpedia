-- Prove2me | solution 1 for Formalism.L2.Pj.unit_ideal_cusp_form_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:26:20.352029+00:00
-- url     : https://prove2.me/submissions/88207c0d-39a7-48fb-bf22-131b7dc0870c

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_cf.hex_69.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalUnitReduction_IsUnitMkOfForallPrime
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Theorems.hex_84.hex_19.Thm_Formalism_L2_Pj_curveUnit_unit_gen
import Theorems.hex_10.hex_02.Thm_Formalism_L2_Pj_phi_unit_product_cusp_forms
import Theorems.hex_1e.hex_d1.Thm_Formalism_L2_Pj_curveUnit_gF_inc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
  (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)
variable {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF)
  (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)) (g0 : (recB h.toLawsCore).Cusp j wF)
namespace Formalism.L2.Pj
theorem _root_.solution [Fintype (Comp (T.Q.Xo j) T.Q.c)]
    {e : ℕ} {w' : WeightFamilies.Wt D j} (θ : (recB h.toLawsCore).Cusp j w') (hw : wadd wF w' = wsmul e wL)
    (hInj : ∀ f : ↥(Frac0 (recPlus h j hj) la G.w),
      (∀ Z : Comp (T.Q.Xo j) T.Q.c, phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w f = 0) →
        f = 0)
    (hone : ∀ Q : Ideal ↥(Frac0 (recPlus h j hj) la G.w), Q.IsPrime → Jid (recPlus h j hj) la G.w ≤ Q →
      ∀ Z Z' : Comp (T.Q.Xo j) T.Q.c,
        RingHom.ker (phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w) ≤ Q →
        RingHom.ker (phiZ (recPlus h j hj) la G.N (Om Z') (formsEvR j hG hT Z') G.w) ≤ Q → Z = Z')
    (hloc : ∀ (Z : Comp (T.Q.Xo j) T.Q.c)
      (r : RZs (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w),
      ∃ a p : ↥(Frac0 (recPlus h j hj) la G.w),
        (∀ Q : Ideal ↥(Frac0 (recPlus h j hj) la G.w), Q.IsPrime → Jid (recPlus h j hj) la G.w ≤ Q →
          RingHom.ker (phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w) ≤ Q → p ∉ Q) ∧
        phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w p * r =
          phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w a)
    (hfd : FiniteDimensional (Kp (recPlus h j hj) la G.N) (OsK (recPlus h j hj) la G.w))
    (hg0 : ∀ Z : Comp (T.Q.Xo j) T.Q.c, evC hG Z ((g0 : (recB h.toLawsCore).Cusp j wF) : T.R j) ≠ 0)
    (hθ : ∀ Z : Comp (T.Q.Xo j) T.Q.c, evC hG Z ((θ : (recB h.toLawsCore).Cusp j w') : T.R j) ≠ 0) :
    IsUnit (toOsK (recPlus h j hj) la G.w (u0 G la g0 θ hw)) :=
  curveUnit_unit_gen (recPlus h j hj) la G.N G.w (fun Z => Om Z) (fun Z => formsEvR j hG hT Z)
    hInj hone hloc hfd _ fun Z => phi_unit_product_cusp_forms G la g0 θ hw (Om Z) (formsEvR j hG hT Z)
      (fun h0 => hg0 Z ((curveUnit_gF_inc h j hj hG hT Z wF g0).symm.trans h0))
      (fun h0 => hθ Z ((curveUnit_gF_inc h j hj hG hT Z w' θ).symm.trans h0))
end Formalism.L2.Pj
