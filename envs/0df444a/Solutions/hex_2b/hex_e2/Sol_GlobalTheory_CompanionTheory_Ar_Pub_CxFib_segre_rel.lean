-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxFib.segre_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:22:38.292839+00:00
-- url     : https://prove2.me/submissions/4c006849-92d1-4efe-bcd7-a7d5edaa66ba

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_04.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SetFibreFiniteOfGoodProj
import Theorems.hex_0a.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxFib_ideal_homog
import Theorems.hex_2a.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_psiPoly
import Theorems.hex_cb.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_segMono
import Theorems.hex_00.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_psiPoly_homog
import Theorems.hex_9d.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segMono_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxFib
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt
open ReciprocityTheory.AnForm.R (conePts)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {e : ℕ}
private lemma weight_blkW_apply_lemma_3 [DecidableEq K] (d : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (blkW ι) d k = ∑ i, d ⟨k, i⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype]
  swap
  · intro p
    exact zero_smul _ _
  rw [Finset.sum_apply, Fintype.sum_sigma]
  simp only [blkW, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
private lemma psi_mem_lemma_4 [DecidableEq K] [∀ k, DecidableEq (ι k)]
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (j : Fin (e + 1)) :
    psiPoly Ψ j ∈ weightedHomogeneousSubmodule ℂ (blkW ι) (fun _ => 1) :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).2 (psiPoly_homog Ψ j)
private lemma mono_segre_lemma_5 [DecidableEq K] [∀ k, DecidableEq (ι k)] :
    ∀ (d : ℕ) (m : (Σ k, ι k) →₀ ℕ), (∀ k, ∑ i, m ⟨k, i⟩ = d) →
      ∃ μ : ((k : K) → ι k) →₀ ℕ, Finsupp.degree μ = d ∧
        ∀ z : (Σ k, ι k) → ℂ, (m.prod fun p e => z p ^ e) = μ.prod fun v e => segre z v ^ e := by
  intro d
  induction d with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      ext ⟨k, i⟩
      exact (Finset.sum_eq_zero_iff.1 (hm k)) i (Finset.mem_univ i)
    refine ⟨0, by simp, fun z => ?_⟩
    simp [hm0]
  | succ d ih =>
    intro m hm
    have hex : ∀ k, ∃ i, m ⟨k, i⟩ ≠ 0 := by
      intro k
      have h1 : ∑ i, m ⟨k, i⟩ ≠ 0 := by
        rw [hm k]
        exact Nat.succ_ne_zero d
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      exact ⟨i, hi⟩
    choose v hv using hex
    set ind : (Σ k, ι k) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun p => if p.2 = v p.1 then 1 else 0) with hind
    have hindv : ∀ p, ind p = if p.2 = v p.1 then 1 else 0 := by
      intro p
      rw [hind, Finsupp.coe_equivFunOnFinite_symm]
    have hle : ind ≤ m := by
      refine Finsupp.le_def.2 (fun p => ?_)
      rw [hindv]
      split_ifs with h
      · obtain ⟨k, i⟩ := p
        simp only at h
        subst h
        exact Nat.one_le_iff_ne_zero.2 (hv k)
      · exact Nat.zero_le _
    set m' := m - ind with hm'
    have hm'm : m' + ind = m := tsub_add_cancel_of_le hle
    have hblk : ∀ k, ∑ i, m' ⟨k, i⟩ = d := by
      intro k
      have h1 := hm k
      rw [← hm'm] at h1
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hindv] at h1
      simp at h1
      omega
    obtain ⟨μ', hμ'd, hμ'⟩ := ih m' hblk
    refine ⟨μ' + Finsupp.single v 1, ?_, fun z => ?_⟩
    · rw [map_add, hμ'd]
      simp [Finsupp.degree_eq_sum, Finsupp.single_apply]
    · rw [← hm'm, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hμ' z]
      congr 1
      rw [Finsupp.prod_single_index]
      swap
      · exact pow_zero _
      rw [pow_one, Finsupp.prod_fintype]
      swap
      · intro p
        exact pow_zero _
      rw [Fintype.prod_sigma]
      simp only [segre]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [Finset.prod_eq_single (v k)]
      · simp [hindv]
      · intro b _ hb
        simp [hindv, hb]
      · simp
private lemma exists_segre_poly_lemma_6 [DecidableEq K] [∀ k, DecidableEq (ι k)] (d : ℕ)
    (b : MvPolynomial (Σ k, ι k) ℂ)
    (hb : b ∈ weightedHomogeneousSubmodule ℂ (blkW ι) (fun _ => d)) :
    ∃ G : MvPolynomial ((k : K) → ι k) ℂ, G.totalDegree ≤ d ∧
      ∀ z : (Σ k, ι k) → ℂ, eval z b = eval (segre z) G := by
  rw [mem_weightedHomogeneousSubmodule] at hb
  have hex : ∀ m : (Σ k, ι k) →₀ ℕ, ∃ μ : ((k : K) → ι k) →₀ ℕ, m ∈ b.support →
      Finsupp.degree μ = d ∧ ∀ z : (Σ k, ι k) → ℂ,
        (m.prod fun p e => z p ^ e) = μ.prod fun v e => segre z v ^ e := by
    intro m
    by_cases hm : m ∈ b.support
    · have hw := hb (MvPolynomial.mem_support_iff.1 hm)
      have hblk : ∀ k, ∑ i, m ⟨k, i⟩ = d := by
        intro k
        rw [← weight_blkW_apply_lemma_3, hw]
      obtain ⟨μ, h1, h2⟩ := mono_segre_lemma_5 d m hblk
      exact ⟨μ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose μ hμ using hex
  refine ⟨∑ m ∈ b.support, monomial (μ m) (coeff m b), ?_, fun z => ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans (le_of_eq ?_)
    rw [← (hμ m hm).1, Finsupp.degree_eq_sum, Finsupp.sum_fintype]
    · rfl
    · intro _
      rfl
  · conv_lhs => rw [b.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [(hμ m hm).2 z]
end GlobalTheory.CompanionTheory.Ar.Pub.CxFib
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxFib
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt
open ReciprocityTheory.AnForm.R (conePts)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxFib
theorem _root_.solution [DecidableEq K] [∀ k, DecidableEq (ι k)] {Q : Ideal (MRingOver ℂ ι)}
    (hQ : IsMultiHomogIdeal Q)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (hΨ : IsSetGoodProj (conePts Q) Ψ)
    (i : (k : K) → ι k) :
    ∃ r : ℕ, 0 < r ∧ ∃ G : Fin (e + 1) → MvPolynomial ((k : K) → ι k) ℂ,
      (∀ j, (G j).totalDegree ≤ r - 1) ∧
      ∀ z ∈ conePts Q, segre z i ^ r = ∑ j, Ψ (segre z) j * eval (segre z) (G j) := by
  have hQh := ideal_homog hQ
  have hvan : segMono ι i ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (Q ⊔ Ideal.span (Set.range (psiPoly Ψ)))) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    show eval x (segMono ι i) = 0
    rw [eval_segMono]
    by_contra hne
    have hne' : ∏ k, x ⟨k, i k⟩ ≠ 0 := hne
    have hblk : ∀ k, x ⟨k, i k⟩ ≠ 0 := fun k =>
      (Finset.prod_ne_zero_iff.1 hne') k (Finset.mem_univ k)
    have hcone : x ∈ conePts Q := by
      show (∀ k, ∃ i, x ⟨k, i⟩ ≠ 0) ∧ ∀ f ∈ Q, eval x f = 0
      refine ⟨fun k => ⟨i k, hblk k⟩, fun f hf => ?_⟩
      have h : eval x f = 0 := hx f (Ideal.mem_sup_left hf)
      exact h
    apply hΨ x hcone
    funext j
    have h : eval x (psiPoly Ψ j) = 0 :=
      hx (psiPoly Ψ j) (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    rw [eval_psiPoly] at h
    exact h
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨n, hn⟩ := hvan
  have hn1 : segMono ι i ^ (n + 1) ∈ Q ⊔ Ideal.span (Set.range (psiPoly Ψ)) := by
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hn
  obtain ⟨q, hq, t, ht, hqt⟩ := Submodule.mem_sup.1 hn1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ht
  have hle1 : (fun _ : K => (1 : ℕ)) ≤ fun _ => n + 1 := Pi.le_def.2 (fun k => by simp)
  have hsN : segMono ι i ^ (n + 1) ∈ weightedHomogeneousSubmodule ℂ (blkW ι) (fun _ => n + 1) := by
    rw [mem_weightedHomogeneousSubmodule]
    have h := (segMono_homog (ι := ι) i).pow (n + 1)
    have e1 : ((n + 1) • fun _ : K => (1 : ℕ)) = fun _ => n + 1 := by
      funext k
      simp
    rwa [e1] at h
  have eN : ((fun _ : K => n + 1) - fun _ => 1) = fun _ : K => n := by
    funext k
    simp
  have key : GradedAlgebra.proj (weightedHomogeneousSubmodule ℂ (blkW ι)) (fun _ => n + 1) q +
      ∑ j, GradedAlgebra.proj (weightedHomogeneousSubmodule ℂ (blkW ι)) (fun _ => n) (a j) *
        psiPoly Ψ j = segMono ι i ^ (n + 1) := by
    have h := congrArg
      (GradedAlgebra.proj (weightedHomogeneousSubmodule ℂ (blkW ι)) (fun _ => n + 1)) hqt
    rw [map_add, map_sum, GradedAlgebra.proj_apply (weightedHomogeneousSubmodule ℂ (blkW ι)) (fun _ => n + 1)
        (segMono ι i ^ (n + 1)),
      DirectSum.decompose_of_mem_same _ hsN] at h
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
      DirectSum.coe_decompose_mul_of_right_mem_of_le _ (psi_mem_lemma_4 Ψ j) hle1, eN]
  have hb : ∀ j, GradedAlgebra.proj (weightedHomogeneousSubmodule ℂ (blkW ι)) (fun _ => n) (a j) ∈
      weightedHomogeneousSubmodule ℂ (blkW ι) (fun _ => n) := by
    intro j
    rw [GradedAlgebra.proj_apply]
    exact SetLike.coe_mem _
  choose G hGdeg hGev using fun j => exists_segre_poly_lemma_6 n _ (hb j)
  have hqQ : GradedAlgebra.proj (weightedHomogeneousSubmodule ℂ (blkW ι)) (fun _ => n + 1) q ∈ Q := by
    rw [GradedAlgebra.proj_apply]
    exact hQh _ hq
  refine ⟨n + 1, Nat.succ_pos n, G, fun j => by simpa using hGdeg j, fun z hz => ?_⟩
  have hk := congrArg (MvPolynomial.eval z) key
  rw [map_add, map_sum, map_pow, eval_segMono, hz.2 _ hqQ, zero_add] at hk
  rw [← hk]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, eval_psiPoly, hGev j z, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Pub.CxFib
