-- Prove2me | Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T00:50:23.460156+00:00
-- url     : https://prove2.me/theorems/bb5ba807-a636-4f34-902e-17483c315298
-- title:
--   NPlaces
-- statement:
--   Definitions and structural lemmas for NPlaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/NPlaces.lean

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_02.hex_ab.Thm_PositivityTheory_Xgf_NI_norm_int_le
import Theorems.hex_3b.hex_da.Thm_PositivityTheory_Xgf_NR_norm_padicNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace PositivityTheory.Xgf
namespace NP
open IsDedekindDomain
variable {k : Type} [Field k] [NumberField k]
theorem norm_int_le {p : Nat.Primes} (j : k →+* ℂ_[p]) (a : 𝓞 k) : ‖j (a : k)‖ ≤ 1 :=
  NI.norm_int_le (j.comp (algebraMap (𝓞 k) k)) a
theorem norm_p_lt (p : Nat.Primes) : ‖((p : ℕ) : ℂ_[p])‖ < 1 := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [NR.norm_padicNat, padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
def vj {p : Nat.Primes} (j : k →+* ℂ_[p]) : HeightOneSpectrum (𝓞 k) where
  asIdeal :=
    { carrier := {a | ‖(j.comp (algebraMap (𝓞 k) k)) a‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul] at *
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_int_le j c)).trans_lt ha }
  isPrime := by
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have := (Ideal.eq_top_iff_one _).1 h
      simp at this
    · simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at hab ⊢
      rw [map_mul, norm_mul] at hab
      by_contra h
      push_neg at h
      have ha := le_antisymm (NI.norm_int_le (j.comp (algebraMap (𝓞 k) k)) a) h.1
      have hb := le_antisymm (NI.norm_int_le (j.comp (algebraMap (𝓞 k) k)) b) h.2
      rw [ha, hb, one_mul] at hab
      exact lt_irrefl _ hab
  ne_bot := by
    intro h
    have : ((p : ℕ) : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := by
      rw [← h]
      show ‖(j.comp (algebraMap (𝓞 k) k)) ((p : ℕ) : 𝓞 k)‖ < 1
      rw [map_natCast]
      exact norm_p_lt p
    rw [Ideal.mem_bot] at this
    exact p.2.ne_zero (by exact_mod_cast this)
end NP
end PositivityTheory.Xgf


