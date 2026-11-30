-- Prove2me | solution 1 for UpperTheory.HF.LocStab.stab_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:51:21.732584+00:00
-- url     : https://prove2.me/submissions/ef65046e-49d2-47bd-beb0-d593dfc924a8

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
import Theorems.hex_f2.hex_d8.Thm_UpperTheory_HF_LocStab_ringHom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (c : E →+* PadicAlgCl l) {α : E}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (s : E ≃ₐ[ℚ] E)
    (v : HeightOneSpectrum (𝓞 E)) (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hroot : aeval (c (s α)) (minpoly ℚ_[l] (c α)) = 0) :
    s • v.asIdeal = v.asIdeal := by
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ_[l]) (L := PadicAlgCl l)
    (Algebra.IsAlgebraic.isAlgebraic (c α)) hroot
  have hcomp : ((σ : PadicAlgCl l →+* PadicAlgCl l).comp c) = c.comp (s : E →+* E) :=
    ringHom_ext hα _ _ hσ
  have hn : ∀ x : E, ‖c (s x)‖ = ‖c x‖ := fun x => by
    have h := DFunLike.congr_fun hcomp x
    change σ (c x) = c (s x) at h
    rw [← h]
    exact (spectralNorm_eq_of_equiv σ (c x)).symm
  have hmem : ∀ x : 𝓞 E, s • x ∈ v.asIdeal ↔ x ∈ v.asIdeal := fun x => by
    rw [hc, hc]
    exact iff_of_eq (congrArg (· < (1 : ℝ)) (hn x))
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hmem (s⁻¹ • y), smul_inv_smul]
end UpperTheory.HF.LocStab
