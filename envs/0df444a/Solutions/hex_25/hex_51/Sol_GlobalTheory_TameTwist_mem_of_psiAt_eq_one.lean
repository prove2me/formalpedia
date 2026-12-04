-- Prove2me | solution 1 for GlobalTheory.TameTwist.mem_of_psiAt_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:39.423315+00:00
-- url     : https://prove2.me/submissions/d321e422-bc0d-4cf1-8090-9cfcf79846cb

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_63.hex_40.Thm_Formalism_UG_P_glint_exists_approx
import Theorems.hex_aa.hex_5c.Thm_GlobalTheory_HeckeEps_psiAt_add
import Theorems.hex_ef.hex_ef.Thm_GlobalTheory_HeckeEps_psiAt_conductor
import Theorems.hex_f6.hex_a5.Thm_GlobalTheory_HeckeEps_psiAt_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TameTwist
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((2 + diffExp w : ℕ) : ℤ))) {d : 𝓞 E}
    (h : ∀ z : 𝓞 E, z ∈ w.asIdeal → psiAt w (algebraMap E (w.adicCompletion E) ((d : E) * z / c)) = 1) :
    d ∈ w.asIdeal := by
  by_contra hd
  obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
  have hval : ∀ x : E, Valued.v (algebraMap E (w.adicCompletion E) x) = w.valuation E x := fun x =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
  have hd1 : w.valuation E (d : E) = 1 := (w.valuation_eq_one_iff_notMem (K := E)).2 hd
  have hπ1 : w.valuation E (π : E) = WithZero.exp (-1) := by
    rw [← hπ, ← w.valuation_of_algebraMap (K := E)]
  have hπP : π ∈ w.asIdeal := by
    rw [← w.intValuation_lt_one_iff_mem, hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  set t := algebraMap E (w.adicCompletion E) ((d : E) * π / c) with ht_def
  have ht : Valued.v t = WithZero.exp ((1 + diffExp w : ℕ) : ℤ) := by
    rw [ht_def, hval, map_div₀, map_mul, hd1, hπ1, hc, one_mul, ← WithZero.exp_sub]
    congr 1
    push_cast
    ring
  have hnot : ¬ ∀ r ∈ w.adicCompletionIntegers E, psiAt w (t * r) = 1 := by
    rw [psiAt_conductor, ht, WithZero.exp_le_exp]
    push_cast
    omega
  push_neg at hnot
  obtain ⟨r, hr, hψ⟩ := hnot
  obtain ⟨r₀, hr₀⟩ := Formalism.UG.P.glint_exists_approx w ⟨r, hr⟩
  apply hψ
  have hr₀' : Valued.v (r - algebraMap (𝓞 E) (w.adicCompletion E) r₀) ≤ WithZero.exp (-1) := by
    have h1 : Valued.v (r - algebraMap (𝓞 E) (w.adicCompletion E) r₀) < 1 := hr₀
    generalize Valued.v (r - algebraMap (𝓞 E) (w.adicCompletion E) r₀) = x at h1 ⊢
    by_cases hx : x = 0
    · rw [hx]; exact zero_le'
    rw [← WithZero.exp_log hx] at h1 ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
    rw [WithZero.exp_le_exp]; omega
  have e : t * r = algebraMap E (w.adicCompletion E) ((d : E) * ((π * r₀ : 𝓞 E) : E) / c) +
      t * (r - algebraMap (𝓞 E) (w.adicCompletion E) r₀) := by
    rw [ht_def, IsScalarTower.algebraMap_apply (𝓞 E) E (w.adicCompletion E) r₀,
      show (d : E) * ((π * r₀ : 𝓞 E) : E) / c = ((d : E) * π / c) * algebraMap (𝓞 E) E r₀ by
        rw [show algebraMap (𝓞 E) E r₀ = (r₀ : E) from rfl]; push_cast; ring, map_mul]
    ring
  rw [e, psiAt_add, h _ (Ideal.mul_mem_right _ _ hπP), one_mul]
  apply psiAt_eq_one
  rw [map_mul, ht]
  calc WithZero.exp ((1 + diffExp w : ℕ) : ℤ) * Valued.v (r - algebraMap (𝓞 E) (w.adicCompletion E) r₀)
      ≤ WithZero.exp ((1 + diffExp w : ℕ) : ℤ) * WithZero.exp (-1) := by gcongr
    _ = WithZero.exp (diffExp w : ℤ) := by rw [← WithZero.exp_add]; congr 1; push_cast; ring
end GlobalTheory.TameTwist
