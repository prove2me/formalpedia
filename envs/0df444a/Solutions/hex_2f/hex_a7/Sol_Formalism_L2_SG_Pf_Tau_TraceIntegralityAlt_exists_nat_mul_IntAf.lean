-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_IntAf
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:12:28.159083+00:00
-- url     : https://prove2.me/submissions/1f16fa87-4afa-4400-8293-7a0c5f5de0e3

import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt

theorem aux_mul {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by
  have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  have h : IsIntegral ℤ ((d.natAbs : K) * e) := by
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : K) * e = d • e := by
        rw [zsmul_eq_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi
    · have : (d.natAbs : K) * e = -(d • e) := by
        rw [zsmul_eq_mul, ← neg_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi.neg
  exact ⟨⟨_, h⟩, rfl⟩
end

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
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (a : E ⊗[F] Formalism.MainNotions.S.Af F) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : E ⊗[F] Formalism.MainNotions.S.Af F) * a ∈ Formalism.MainNotions.S.IntAf F E  := by
  have adele : ∀ f : FiniteAdeleRing (𝓞 F) F, ∃ m : ℕ, 1 ≤ m ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (m : v.adicCompletion F) * f v ∈ v.adicCompletionIntegers F := by
    intro f
    have bad : {v : HeightOneSpectrum (𝓞 F) | f v ∉ v.adicCompletionIntegers F}.Finite :=
      Filter.eventually_cofinite.mp f.2
    have one : ∀ v : HeightOneSpectrum (𝓞 F), ∃ m : ℕ, 1 ≤ m ∧ (m : v.adicCompletion F) * f v ∈ v.adicCompletionIntegers F := by
      intro v
      set N := Ideal.absNorm v.asIdeal with hN
      have N0 : N ≠ 0 := by
        rw [hN, Ne, Ideal.absNorm_eq_zero_iff]
        exact v.ne_bot
      have Nmem : (N : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
      have lt : ‖(N : v.adicCompletion F)‖ < 1 := by
        have h1 : (N : v.adicCompletion F) = ((algebraMap (𝓞 F) F (N : 𝓞 F) : F) : v.adicCompletion F) := by
          rw [map_natCast]
          exact (map_natCast (algebraMap F (v.adicCompletion F)) N).symm
        rw [h1]
        refine Valued.toNormedField.norm_lt_one_iff.mpr ?_
        rw [v.valuedAdicCompletion_eq_valuation', v.valuation_lt_one_iff_dvd]
        exact Ideal.dvd_span_singleton.mpr Nmem
      have t : Filter.Tendsto (fun k : ℕ => (N : v.adicCompletion F) ^ k * f v) Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const (f v)
        rwa [zero_mul] at this
      have nb : {x : v.adicCompletion F | ‖x‖ < 1} ∈ nhds (0 : v.adicCompletion F) := by
        have : {x : v.adicCompletion F | ‖x‖ < 1} = Metric.ball 0 1 := by
          ext x; simp [Metric.mem_ball, dist_zero_right]
        rw [this]; exact Metric.ball_mem_nhds _ one_pos
      obtain ⟨k, hk⟩ := (t.eventually nb).exists
      refine ⟨N ^ k, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero N0), ?_⟩
      rw [Nat.cast_pow]
      exact Valued.toNormedField.norm_le_one_iff.mp (le_of_lt hk)
    choose g g1 g2 using one
    set M := ∏ v ∈ bad.toFinset, g v with hM
    refine ⟨M, Finset.one_le_prod' fun v _ => g1 v, fun v => ?_⟩
    by_cases hv : f v ∈ v.adicCompletionIntegers F
    · exact mul_mem (natCast_mem _ M) hv
    · have : g v ∣ M := Finset.dvd_prod_of_mem g (bad.mem_toFinset.mpr hv)
      obtain ⟨q, hq⟩ := this
      rw [hq, Nat.cast_mul, mul_comm (g v : v.adicCompletion F), mul_assoc]
      exact mul_mem (natCast_mem _ q) (g2 v)
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨1, le_rfl, by rw [mul_zero]; exact zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨m, hm, h1⟩ := hx
    obtain ⟨m', hm', h2⟩ := hy
    refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
    have e : ((m * m' : ℕ) : E ⊗[F] Formalism.MainNotions.S.Af F) * (x + y)
        = (m' : E ⊗[F] Formalism.MainNotions.S.Af F) * ((m : E ⊗[F] Formalism.MainNotions.S.Af F) * x)
          + (m : E ⊗[F] Formalism.MainNotions.S.Af F) * ((m' : E ⊗[F] Formalism.MainNotions.S.Af F) * y) := by
      push_cast; ring
    rw [e]
    exact add_mem (mul_mem (natCast_mem _ _) h1) (mul_mem (natCast_mem _ _) h2)
  | tmul c f =>
    obtain ⟨m, hm, r, hr⟩ := aux_mul c
    obtain ⟨m', hm', h2⟩ := adele f
    refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
    have cint : (m : E) * c ∈ Formalism.UG.intOE E := by
      rw [← hr]
      first
        | exact r.2
        | exact ⟨r, rfl⟩
    have fint : (m' : Formalism.MainNotions.S.Af F) * f ∈ Formalism.UG.intAd F := fun v => h2 v
    have e : ((m * m' : ℕ) : E ⊗[F] Formalism.MainNotions.S.Af F) * (c ⊗ₜ[F] f)
        = (((m : E) * c) ⊗ₜ[F] (1 : Formalism.MainNotions.S.Af F)) *
          ((1 : E) ⊗ₜ[F] ((m' : Formalism.MainNotions.S.Af F) * f)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Nat.cast_mul]
      have a1 : ((m : E) * c) ⊗ₜ[F] ((m' : Formalism.MainNotions.S.Af F) * f)
          = ((m : E ⊗[F] Formalism.MainNotions.S.Af F) * (m' : E ⊗[F] Formalism.MainNotions.S.Af F)) * (c ⊗ₜ[F] f) := by
        have u : ((m : E ⊗[F] Formalism.MainNotions.S.Af F)) = (m : E) ⊗ₜ[F] 1 := rfl
        have w : ((m' : E ⊗[F] Formalism.MainNotions.S.Af F)) = (1 : E) ⊗ₜ[F] (m' : Formalism.MainNotions.S.Af F) := by
          have := (map_natCast (Algebra.TensorProduct.includeRight : Formalism.MainNotions.S.Af F →ₐ[F] E ⊗[F] Formalism.MainNotions.S.Af F) m').symm
          exact this
        rw [u, w, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact a1.symm
    rw [e]
    refine mul_mem ?_ ?_
    · unfold Formalism.MainNotions.S.IntAf Formalism.UG.tensInt
      exact Subring.subset_closure (Or.inl ⟨⟨_, cint⟩, rfl⟩)
    · unfold Formalism.MainNotions.S.IntAf Formalism.UG.tensInt
      exact Subring.subset_closure (Or.inr ⟨⟨_, fint⟩, rfl⟩)

