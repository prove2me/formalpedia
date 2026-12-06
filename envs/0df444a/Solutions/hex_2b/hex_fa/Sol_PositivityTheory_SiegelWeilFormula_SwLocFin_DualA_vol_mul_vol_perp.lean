-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.vol_mul_vol_perp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:56:37.175661+00:00
-- url     : https://prove2.me/submissions/2d14ad83-27e2-40a2-b86e-05f602a9ea5e

import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Theorems.hex_2f.hex_83.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_ballH
import Theorems.hex_5d.hex_5f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_perpH
import Theorems.hex_16.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_ballH
import Theorems.hex_88.hex_2c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_perp_bound
import Theorems.hex_b3.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_psiV_trPair_add_left
import Theorems.hex_bc.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_setIntegral_char_subgroup
import Theorems.hex_60.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_zero_right
import Theorems.hex_1d.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero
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
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
variable {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}
theorem solution (h : Hyp σ M J n ψ v μv νv lam L₁ L₂ Φv g T) (R : ℝ) (hR : 0 < R) :
    νv.real (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) *
      νv.real (perpH σ ψ v (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n))) = 1 := by
  have := h.sdH.1
  obtain ⟨C₀, hC₀, hperp⟩ := perp_bound v σ h.cm h.chr n
  set Λ := ballH v σ n R hR.le with hΛdef
  have hΛc : IsCompact (Λ : Set (HermR (Fv F v) σ n)) := isCompact_ballH v σ n R hR.le
  have hΛo : IsOpen (Λ : Set (HermR (Fv F v) σ n)) := isOpen_ballH v σ n R hR
  have hΛm : MeasurableSet (Λ : Set (HermR (Fv F v) σ n)) := hΛc.isClosed.measurableSet
  have hPc : IsCompact (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))) := isCompact_perpH h.chr hC₀ hperp R hR
  have hPm : MeasurableSet (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))) := hPc.isClosed.measurableSet
  let Φ0 : HermR (Fv F v) σ n → ℂ := (Λ : Set (HermR (Fv F v) σ n)).indicator (fun _ => 1)
  have hΦ0c : Continuous Φ0 := IsClopen.continuous_indicator ⟨hΛc.isClosed, hΛo⟩ continuous_const
  have hΦ0s : HasCompactSupport Φ0 := HasCompactSupport.intro hΛc (fun x hx => Set.indicator_of_notMem hx _)
  have hhat : (fun y => ∫ x, Φ0 x * psiV F ψ v (pairHerm (Fv F v) σ n x y) ∂νv) =
      (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))).indicator
        (fun _ => ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ)) := by
    funext y
    have e1 : ∫ x, Φ0 x * psiV F ψ v (pairHerm (Fv F v) σ n x y) ∂νv =
        ∫ x in (Λ : Set (HermR (Fv F v) σ n)), psiV F ψ v (trPair (Fv F v) x.1 y.1) ∂νv := by
      rw [← integral_indicator hΛm]
      congr 1; funext x
      simp only [Φ0]
      by_cases hx : x ∈ (Λ : Set (HermR (Fv F v) σ n))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    rw [e1, setIntegral_char_subgroup νv Λ hΛm (fun x => psiV F ψ v (trPair (Fv F v) x.1 y.1))
      (fun b b' => psiV_trPair_add_left ψ y.1 b b')]
    by_cases hy : ∀ x ∈ Λ, psiV F ψ v (trPair (Fv F v) x.1 y.1) = 1
    · rw [if_pos hy, Set.indicator_of_mem (show y ∈ perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n)) from
        fun b hb => hy b hb)]
    · rw [if_neg hy, Set.indicator_of_notMem (show y ∉ perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n)) from
        fun h' => hy fun b hb => h' b hb)]
  have hint : Integrable (fun y => ∫ x, Φ0 x * psiV F ψ v (pairHerm (Fv F v) σ n x y) ∂νv) νv := by
    rw [hhat]
    exact (integrable_indicator_iff hPm).2 (integrableOn_const hPc.measure_lt_top.ne)
  have key := h.sdH.2 Φ0 hΦ0c hΦ0s hint 0
  have hhat' := congrFun hhat
  simp only [] at key hhat'
  simp only [hhat'] at key
  have h0 : ∀ y : HermR (Fv F v) σ n, psiV F ψ v (pairHerm (Fv F v) σ n y 0) = 1 := by
    intro y
    show psiV F ψ v (trPair (Fv F v) y.1 (0 : HermR (Fv F v) σ n).1) = 1
    rw [AddSubgroup.coe_zero, trPair_zero_right, psiV_zero]
  simp only [h0, mul_one, neg_zero] at key
  have hΦ00 : Φ0 0 = 1 := by
    simp only [Φ0]
    exact Set.indicator_of_mem (show (0 : HermR (Fv F v) σ n) ∈ (Λ : Set (HermR (Fv F v) σ n)) from Λ.zero_mem) _
  rw [integral_indicator hPm, setIntegral_const, hΦ00] at key
  have key' : ((νv.real (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))) * νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_mul]; simpa [Complex.real_smul] using key
  rw [mul_comm]
  exact_mod_cast key'
