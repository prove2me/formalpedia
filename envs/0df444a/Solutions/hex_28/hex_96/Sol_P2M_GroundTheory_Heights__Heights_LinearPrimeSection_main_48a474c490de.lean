-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_main_48a474c490de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:47.753132+00:00
-- url     : https://prove2.me/submissions/82e86a76-ca60-480e-99fe-0aa39e1de72e

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_34.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f
import Theorems.hex_7b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_comp_3f781ccd1395
import Theorems.hex_68.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_key_4424c9fdddd8
import Theorems.hex_56.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_cutForms_indep_8bdf2003b03c
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {n : ℕ} (α : T → k) (M : T → Fin (n + 2) → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (hM : LinFormsIndep M) (c : T) (hc : graphSecond c ∉ linPrime α M) :
    ∃ M' : T → Fin (n + 1) → k, LinFormsIndep M' ∧
      divSupp (linPrime α M) (graphSecond c) = {linPrime α M'} ∧
      multAt (linPrime α M ⊔ Ideal.span {graphSecond c}) (linPrime α M') = 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, M c j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc
    rw [linPrime, RingHom.mem_ker, linPointMap_graphSecond, ellForm]
    simp [hall]
  have hInd := cutForms_indep M hM c j₀
  set M' := cutForms M c j₀ with hM'
  set V := linPrime α M with hV
  set W := linPrime α M' with hW
  set J := V ⊔ Ideal.span {graphSecond c} with hJ
  have hcomp : ∀ g, linPointMap α M' g = subst M c j₀ (linPointMap α M g) := by
    intro g
    rw [hM', ← subst_comp]
    rfl
  have hWprime : W.IsPrime := RingHom.ker_isPrime _
  have hVW : V ≤ W := by
    intro g hg
    rw [hV, linPrime, RingHom.mem_ker] at hg
    rw [hW, linPrime, RingHom.mem_ker, hcomp, hg, map_zero]
  have hYc : graphSecond c ∈ W := by
    rw [hW, linPrime, RingHom.mem_ker, linPointMap_graphSecond, ellForm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : M' c j = 0 := by
      simp only [hM', cutForms]
      field_simp
      ring
    rw [this, C_0, zero_mul]
  have hJW : J ≤ W := sup_le hVW ((Ideal.span_singleton_le_iff_mem _).mpr hYc)
  obtain ⟨s₀, hs₀⟩ : ∃ s, α s ≠ 0 := by
    by_contra hall
    push Not at hall
    have hb : Submodule.span ℤ (Set.range α) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨t, rfl⟩; exact hall t)
    rw [hb] at hα
    exact bot_ne_top hα
  have hX : ∀ s, α s ≠ 0 → graphFirst s ∉ W := by
    intro s hs hmem
    rw [hW, linPrime, RingHom.mem_ker, LinPrimeExample.linPointMap_first] at hmem
    simp [hs] at hmem
  have hJmem : ∀ s g, g ∈ W → ∃ N, graphFirst s ^ N * g ∈ J := by
    intro s g hg
    obtain ⟨N, h', hmem⟩ := key α M hα hM c j₀ hj₀ s g hg
    refine ⟨N, ?_⟩
    have := J.add_mem (Ideal.mem_sup_left hmem)
      (Ideal.mem_sup_right (Ideal.mul_mem_right h' _ (Ideal.mem_span_singleton_self (graphSecond c))))
    simpa using this
  have absorb : ∀ P : Ideal (MRing (stackedBlocks T)), P.IsPrime → J ≤ P → ∀ s, graphFirst s ∉ P → W ≤ P := by
    intro P hP hJP s hs g hg
    obtain ⟨N, hN⟩ := hJmem s g hg
    rcases hP.mem_or_mem (hJP hN) with h4 | h4
    · exact absurd (hP.mem_of_pow_mem N h4) hs
    · exact h4
  have hMin : W ∈ J.minimalPrimes :=
    ⟨⟨hWprime, hJW⟩, fun Q hQ hQW => absorb Q hQ.1 hQ.2 s₀ fun h => hX s₀ hs₀ (hQW h)⟩
  have hRel : IsRelevant W := by
    rintro (⟨⟩ | ⟨⟩)
    · exact ⟨s₀, hX s₀ hs₀⟩
    · by_contra hall
      push Not at hall
      have hw := hInd (Pi.single 0 1) fun t => by
        have h1 := hall t
        rw [hW, linPrime, RingHom.mem_ker] at h1
        have h2 := congrArg (MvPolynomial.eval fun o : Option (Fin (n + 1)) =>
          o.elim (0 : k) (Pi.single (0 : Fin (n + 1)) (1 : k))) h1
        simpa [linPointMap] using h2
      simpa using congrFun hw 0
  refine ⟨M', hInd, ?_, ?_⟩
  · ext P
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hPmin, hPrel⟩
      obtain ⟨i, hi⟩ := hPrel (Sum.inl ())
      have hWP : W ≤ P := absorb P hPmin.1.1 hPmin.1.2 i hi
      exact le_antisymm (hPmin.2 ⟨hWprime, hJW⟩ hWP) hWP
    · rintro rfl
      exact ⟨hMin, hRel⟩
  · unfold multAt
    rw [dif_pos hWprime]
    have := hWprime
    have hsimple : IsSimpleModule (Localization.AtPrime W) (LocalizedModule W.primeCompl (MRing (stackedBlocks T) ⧸ J)) := by
      rw [isSimpleModule_iff_toSpanSingleton_surjective]
      refine ⟨⟨⟨LocalizedModule.mk 1 1, 0, fun h0 => ?_⟩⟩, ?_⟩
      · rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
        obtain ⟨u, hu⟩ := h0
        simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def, mul_one,
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hu
        exact u.2 (hJW hu)
      · intro x hx y
        induction x using LocalizedModule.induction_on with
        | h m s =>
        induction y using LocalizedModule.induction_on with
        | h m' s' =>
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
        obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective m'
        have hg : g ∉ W := by
          intro hgW
          apply hx
          obtain ⟨N, hN⟩ := hJmem s₀ g hgW
          rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
          refine ⟨⟨graphFirst s₀ ^ N, fun h => hX s₀ hs₀ (hWprime.mem_of_pow_mem N h)⟩, ?_⟩
          simp only [smul_zero, Submonoid.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
            Ideal.Quotient.eq_zero_iff_mem]
          have := J.mul_mem_left (s : MRing (stackedBlocks T)) hN
          convert this using 1
          ring
        refine ⟨Localization.mk (g' * s) ⟨g * s', W.primeCompl.mul_mem hg s'.2⟩, ?_⟩
        rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, ← map_mul]
        congr 1
        ring
    rw [Module.length_eq_one]
    rfl
end GroundTheory.Heights₂.Heights.LinearPrimeSection
