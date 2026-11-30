-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_quotient_pow_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:18.644084+00:00
-- url     : https://prove2.me/submissions/a0f7fc1b-ec42-428a-830e-2efb416e88ba

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree
import Theorems.hex_c2.hex_5e.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff_forall_support


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank K (MvPolynomial (Fin d) K ⧸ idealOfVars (Fin d) K ^ r) =
      (r - 1 + d).choose d := by
  set φ := (Ideal.Quotient.mkₐ K (idealOfVars (Fin d) K ^ r)).toLinearMap ∘ₗ
    (restrictTotalDegree (Fin d) K (r - 1)).subtype with hφ
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, hφ, LinearMap.range_comp, Submodule.range_subtype]
    exact map_restrictTotalDegree_eq_top_of_pow_idealOfVars_le le_rfl
  have hinj : Function.Injective φ := by
    intro f g hfg
    have h1 : (f : MvPolynomial (Fin d) K) - g ∈ idealOfVars (Fin d) K ^ r :=
      Ideal.Quotient.eq.mp hfg
    have h2 : (f : MvPolynomial (Fin d) K) - g ∈ restrictTotalDegree (Fin d) K (r - 1) :=
      Submodule.sub_mem _ f.2 g.2
    rw [mem_pow_idealOfVars_iff] at h1
    rw [mem_restrictTotalDegree_iff_forall_support] at h2
    have h3 : ((f : MvPolynomial (Fin d) K) - g).support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      have := h1 α hα
      have := h2 α hα
      omega
    exact Subtype.ext (sub_eq_zero.mp (support_eq_empty.mp h3))
  rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, finrank_restrictTotalDegree]
end Nikodym.LowerBound
