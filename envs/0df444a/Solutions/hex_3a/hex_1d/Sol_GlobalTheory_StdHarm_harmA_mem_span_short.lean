-- Prove2me | solution 1 for GlobalTheory.StdHarm.harmA_mem_span_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:58:33.022139+00:00
-- url     : https://prove2.me/submissions/3103f614-8717-4cb8-98c9-7f0ea26603d9

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodularStatement
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Theorems.hex_83.hex_b8.Thm_GlobalTheory_StdHarm_std_fg
import Theorems.hex_c5.hex_fc.Thm_GlobalTheory_StdHarm_std_unimod
import Theorems.hex_51.hex_39.Thm_GlobalTheory_StdHarm_harmL_std
import Theorems.hex_3b.hex_5e.Thm_GlobalTheory_T_exists_short_harmonic_family_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.StdHarm
open MvPolynomial
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
variable {H : Host E} {Dw : Datum H} {l : Level H} (c : Coeff l)
namespace GlobalTheory.StdHarm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (n : ℕ), (∀ a : (E →+* ℂ) × ℕ → ℕ, harmL (Dw := Dw) c (⟨stdLat E n⟩ : GenLat E n) a = harmA c a n) ∧ (Dw.p + Dw.q ≤ n → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (L : ℝ), 2 ≤ L → Real.log (FD.rdE E) ≤ 2 * L → Real.log (FD.fdeg E) ≤ 2 * L → Real.log (1 + DF Dw a) ≤ 2 * L → Real.log n ≤ L → ∀ P ∈ harmA (Dw := Dw) c a n, P ∈ Submodule.span c.F {Q : MvPolynomial (LtN Dw n) c.F | Q ∈ harmA c a n ∧ ∀ σ' : c.F →+* ℂ, Real.log (∑ m ∈ Q.support, ‖σ' (Q.coeff m)‖) ≤ 140 * (Dw.p + Dw.q : ℕ) * L * DF Dw a}) := by
  intro E _ _ _ H Dw l c n
  refine ⟨harmL_std c n, fun hn a L hL h1 h2 h3 h4 P hP => ?_⟩
  obtain ⟨S, hS, hspan, -⟩ := GlobalTheory.T.exists_short_harmonic_family_unimodular E H Dw l c n ⟨stdLat E n⟩ (std_unimod n) (std_fg n)
    hn a L hL h1 h2 h3 h4
  refine Submodule.span_mono (fun Q hQ => ?_) (hspan P hP.1)
  exact ⟨harmL_std c n a ▸ (hS Q hQ).1, (hS Q hQ).2⟩
end GlobalTheory.StdHarm
