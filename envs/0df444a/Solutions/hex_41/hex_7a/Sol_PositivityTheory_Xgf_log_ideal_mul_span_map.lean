-- Prove2me | solution 1 for PositivityTheory.Xgf.log_ideal_mul_span_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:17:45.488796+00:00
-- url     : https://prove2.me/submissions/c242e686-5000-4a68-bb30-a4c9a4e3e55d

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Theorems.hex_02.hex_ab.Thm_PositivityTheory_Xgf_NI_norm_int_le
import Theorems.hex_37.hex_bd.Thm_PositivityTheory_Xgf_NI_logIdeal_eq
import Theorems.hex_89.hex_bb.Thm_PositivityTheory_Xgf_padic_logIdeal_max_element

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (p : Nat.Primes) (j : 𝓞 E →+* ℂ_[p]), Function.Injective j → (∀ I J : Ideal (𝓞 E), I ≠ ⊥ → J ≠ ⊥ → logIdeal j (I * J) = logIdeal j I + logIdeal j J) ∧ (∀ a : 𝓞 E, logIdeal j (Ideal.span {a}) = Real.log ‖j a‖) ∧ ∀ e : 𝓞 E ≃+* 𝓞 E, ∀ I : Ideal (𝓞 E), logIdeal j (I.map (e : 𝓞 E →+* 𝓞 E)) = logIdeal (j.comp (e : 𝓞 E →+* 𝓞 E)) I := by
  intro E _ _ p j hj
  refine ⟨fun I J hI hJ => ?_, fun a => ?_, fun e I => ?_⟩
  · obtain ⟨a, haI, ha0, hla, ea⟩ := padic_logIdeal_max_element E p j I hj hI
    obtain ⟨b, hbJ, hb0, hlb, eb⟩ := padic_logIdeal_max_element E p j J hj hJ
    have hle : ∀ c ∈ I * J, ‖j c‖ ≤ ‖j (a * b)‖ := by
      intro c hc
      rw [map_mul, norm_mul]
      refine Submodule.mul_induction_on (C := fun c => ‖j c‖ ≤ ‖j a‖ * ‖j b‖) hc (fun m hm n hn => ?_) (fun x y hx hy => ?_)
      · rw [map_mul, norm_mul]
        exact mul_le_mul (hla m hm) (hlb n hn) (norm_nonneg _) (norm_nonneg _)
      · rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    rw [NI.logIdeal_eq j (I * J) (Ideal.mul_mem_mul haI hbJ) hle, ea, eb, map_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 fun h => ha0 (hj (by rw [h, map_zero])))
        (norm_ne_zero_iff.2 fun h => hb0 (hj (by rw [h, map_zero])))]
  · refine NI.logIdeal_eq j _ (Ideal.mem_span_singleton_self a) fun b hb => ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (NI.norm_int_le j r)
  · unfold logIdeal
    congr 1
    let eq : I ≃ I.map (e : 𝓞 E →+* 𝓞 E) :=
      { toFun := fun x => ⟨e x, Ideal.mem_map_of_mem _ x.2⟩
        invFun := fun y => ⟨e.symm y, by
          obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective (e : 𝓞 E →+* 𝓞 E) e.surjective).1 y.2
          have : e.symm (y : 𝓞 E) = x := by rw [← hxy]; exact e.symm_apply_apply x
          rw [this]; exact hx⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y) }
    exact (eq.iSup_congr fun x => rfl).symm
end PositivityTheory.Xgf
