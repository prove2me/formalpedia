-- Prove2me | solution 1 for GlobalTheory.UnrEuler.hasProd_Lv_charL_of_ramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:53.261898+00:00
-- url     : https://prove2.me/submissions/e22f41ce-7d7e-4332-a4c3-def35ff90280

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompat
import Theorems.hex_2a.hex_25.Thm_GlobalTheory_LFun_Bounded_converges
import Theorems.hex_e0.hex_57.Thm_GlobalTheory_LFun_hasProd_Lv
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_LFun_norm_val
import Theorems.hex_2d.hex_b2.Thm_GlobalTheory_UnrEuler_eulerProd_eq_of_param_eq_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ν : Chr F E) (T S₀ : Set (Pl F)) (hT : S₀ ⊆ T)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ T → w.under (𝓞 F) ∉ S₀ → ¬ UnrAt ν w) (s : ℂ)
    (hs : 1 < s.re) : Converges (above E T) (charFam ν) s ∧
      HasProd (fun v : {v : Pl F // v ∉ T} => Lv (charFam ν) v.1 s) (charL ν S₀ s) := by
  have hb : Bounded (above E T) (charFam ν) 1 0 := fun w _ => by
    unfold charFam
    split_ifs
    · refine ⟨by simp, fun b hb => ?_⟩
      rw [Multiset.mem_singleton.1 hb, Real.rpow_zero]
      exact (norm_val ν w).le
    · simp
  have hc : Converges (above E T) (charFam ν) s := hb.converges (by simpa using hs)
  refine ⟨hc, ?_⟩
  have e : charL ν S₀ s = LS T (charFam ν) s :=
    eulerProd_eq_of_param_eq_zero (T := above E T) (T' := above E S₀) (fun w hw => hT hw) (fun w h1 h2 => if_neg (h w h1 h2)) s
  rw [e]
  exact hasProd_Lv hc
