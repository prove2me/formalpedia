-- Prove2me | Definitions.hex_81.hex_31.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_FinitePart
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_FinitePart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:41:02.669488+00:00
-- url     : https://prove2.me/theorems/813170b2-8700-576f-afea-28d593afba64
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_FinitePart
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_FinitePart` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_FinitePart of the rnote repository at 10f18208.

import Definitions.hex_26.hex_23.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! UNCOMPILED / NOT RUN. Ordinary calculus for the regularized Watson pole. -/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology

/-- Inversion symmetry forces the derivative at its fixed point 1 to vanish. -/
theorem hasDerivAt_zero_of_inv_symmetry212 {A : ℂ → ℂ}
    (hA : DifferentiableAt ℂ A 1) (hsym : ∀ s : ℂ, s ≠ 0 → A s⁻¹ = A s) :
    HasDerivAt A 0 1 := by
  have he : (fun s : ℂ => A s⁻¹) =ᶠ[𝓝 (1 : ℂ)] A := by
    filter_upwards [show {0}ᶜ ∈ 𝓝 (1 : ℂ) from
      isOpen_compl_singleton.mem_nhds (by norm_num)] with s hs
    exact hsym s hs
  have hA' : HasDerivAt A (deriv A 1) ((1 : ℂ)⁻¹) := by simpa using hA.hasDerivAt
  have hc : HasDerivAt (fun s : ℂ => A s⁻¹) (-deriv A 1) 1 := by
    first | exact hA'.comp 1 ((hasDerivAt_id (1 : ℂ)).inv (by norm_num))
          | (have hsimpa_aux := hA'.comp 1 ((hasDerivAt_id (1 : ℂ)).inv (by norm_num)); simp at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hA'.comp 1 ((hasDerivAt_id (1 : ℂ)).inv (by norm_num)); simp at hsimpa_aux ⊢; exact hsimpa_aux)
          | (convert hA'.comp 1 ((hasDerivAt_id (1 : ℂ)).inv (by norm_num)) using 2 <;> first | rfl | (funext n; simp) | simp)
          | simpa using hA'.comp 1 ((hasDerivAt_id (1 : ℂ)).inv (by norm_num))
  have hd : -deriv A 1 = deriv A 1 := hc.deriv.symm.trans he.deriv_eq
  have hz : deriv A 1 = 0 := by linear_combination -hd / 2
  simpa only [hz] using hA.hasDerivAt

/-- The simple pole is subtracted before taking the limit; neither singular summand
has a finite limit separately. -/
theorem finitePart_from_derivative212 {K : ℂ → ℂ} {d : ℂ}
    (hK : HasDerivAt K d 1) (hK1 : K 1 = 1) :
    Tendsto (fun s : ℂ => 1 / (1 - s) - 1 / ((1 - s) * K s))
      (𝓝[≠] (1 : ℂ)) (𝓝 (-d)) := by
  have hs : Tendsto (fun s : ℂ => (K s - K 1) / (s - 1))
      (𝓝[≠] (1 : ℂ)) (𝓝 d) := by
    simpa only [slope_fun_def_field] using hK.tendsto_slope
  have hcont := hK.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (1 : ℂ) ≤ 𝓝 1)
  have hlim := hs.neg.div hcont (by rw [hK1]; norm_num)
  rw [hK1, div_one] at hlim
  have hKn : ∀ᶠ s in 𝓝 (1 : ℂ), K s ≠ 0 :=
    hK.continuousAt.tendsto.eventually
      (isOpen_compl_singleton.mem_nhds (by rw [hK1]; norm_num))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hKn.filter_mono nhdsWithin_le_nhds] with s hs1 hsK
  have hs1' : s ≠ 1 := hs1
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have hsub' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1'.symm
  simp only [Pi.div_apply]
  field_simp [hsub, hsub', hsK]
  ring

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


