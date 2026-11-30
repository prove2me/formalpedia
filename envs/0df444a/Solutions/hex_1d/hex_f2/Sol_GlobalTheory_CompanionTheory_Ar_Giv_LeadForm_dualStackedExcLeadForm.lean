-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.dualStackedExcLeadForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:50.292255+00:00
-- url     : https://prove2.me/submissions/784b41d3-d506-4b59-9b56-72f7171a4041

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
import Theorems.hex_e5.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_frame
import Theorems.hex_50.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_poly
import Theorems.hex_35.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_unif
import Theorems.hex_ed.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_semi_sum
import Theorems.hex_09.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_dualO_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
theorem _root_.solution : GroundTheory.Heights₂.Heights.DualStackedExcLeadForm.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hstack k _ α M hres d n f hf h0
  classical
  obtain ⟨ρ, ρ', σ, hρs, hρ's, hσs, hker, hρ'l, hσl, hα, hM⟩ := hres
  set am := algebraMap (𝓞 K) K with ham
  let P : Ideal (𝓞 K) := RingHom.ker ρ
  have hP : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hρs
  have h0P : P ≠ ⊥ := by
    intro h
    have hinj : Function.Injective ρ := (RingHom.injective_iff_ker_eq_bot ρ).2 h
    have e : 𝓞 K ≃+* k := RingEquiv.ofBijective ρ ⟨hinj, hρs⟩
    exact RingOfIntegers.not_isField K (e.toMulEquiv.isField (Field.toIsField k))
  obtain ⟨π, hπ0, hπP, s₁, hs₁, hs₁y⟩ := unif P hP h0P
  obtain ⟨ι, _, p, s, hs, hpL, hpK, hsp⟩ := frame K i P hP h0P (dualO F') (dualO_fg F' b')
  have hρπ : ρ π = 0 := hπP
  have hρs₁ : ρ s₁ ≠ 0 := hs₁
  have hρs0 : ρ s ≠ 0 := hs
  let pL : ι → dualLattice F' := fun j => ⟨p j, hpL j⟩
  have hcoordp : ∀ v : dualLattice F', ∃ y : ι → 𝓞 K,
      am s • (v : Fin i → K) = ∑ j, am (y j) • p j := by
    intro v
    have h1 := hsp v v.2
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 h1
    refine ⟨y, ?_⟩
    rw [ham, algebraMap_smul, ← hy]
    exact (Finset.sum_congr rfl fun j _ => (algebraMap_smul K (y j) (p j)).symm).symm ▸ rfl
  have hρ'sum := fun (y : ι → 𝓞 K) (q : ι → dualLattice F') (v : dualLattice F') hv =>
    semi_sum ρ (dualLattice F') (dual_stable F') ρ' hρ'l y q v hv
  have hsv : ∀ (μ : 𝓞 K) (v : dualLattice F'), ρ' ⟨am μ • (v : Fin i → K), dual_stable F' μ _ v.2⟩ = ρ μ * ρ' v :=
    fun μ v => hρ'l μ v _ rfl
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ρ' (pL j₀) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨v₀, hv₀⟩ := hρ's 1
    obtain ⟨y₀, hy₀⟩ := hcoordp v₀
    have h1 := hρ'sum y₀ pL ⟨am s • (v₀ : Fin i → K), dual_stable F' s _ v₀.2⟩ hy₀
    rw [hsv, hv₀, mul_one] at h1
    apply hρs0
    rw [h1]
    simp [hcon]
  set lam := ρ' (pL j₀) with hlam
  choose c hc using fun j => hρs (ρ' (pL j) / lam)
  let cc : ι → 𝓞 K := fun j => if j = j₀ then 0 else c j
  let e : ι → Fin i → K := fun j => p j - am (cc j) • p j₀
  have hemem : ∀ j, e j ∈ dualLattice F' := fun j =>
    (dualLattice F').sub_mem (pL j).2 (dual_stable F' _ _ (pL j₀).2)
  let eL : ι → dualLattice F' := fun j => ⟨e j, hemem j⟩
  have he₀ : e j₀ = p j₀ := by simp [e, cc]
  have hρe₀ : ρ' (eL j₀) = lam := by
    rw [hlam]
    congr 1
    exact Subtype.ext he₀
  have hρe : ∀ j, j ≠ j₀ → ρ' (eL j) = 0 := by
    intro j hj
    have h1 : eL j = pL j - ⟨am (c j) • (pL j₀ : Fin i → K), dual_stable F' _ _ (pL j₀).2⟩ := by
      apply Subtype.ext
      simp [eL, e, cc, hj, pL]
    rw [h1, map_sub, hsv, hc, ← hlam]
    field_simp [hj₀]
    simp
  have hei : LinearIndependent K e := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    set A : K := ∑ l, g l * am (cc l) with hA
    have h1 : ∑ j, (g j - if j = j₀ then A else 0) • p j = 0 := by
      have : ∑ j, (g j - if j = j₀ then A else 0) • p j = ∑ j, g j • e j := by
        simp only [e, sub_smul, smul_sub, Finset.sum_sub_distrib, smul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_smul, hA]
      rw [this, hg]
    have h2 := Fintype.linearIndependent_iff.1 hpK _ h1
    have h3 : ∀ j, j ≠ j₀ → g j = 0 := fun j hj => by simpa [hj] using h2 j
    have h4 : A = 0 := by
      rw [hA]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = j₀
      · simp [hl, cc]
      · simp [h3 l hl]
    intro j
    by_cases hj : j = j₀
    · subst hj
      simpa [h4] using h2 j
    · exact h3 j hj
  have hcoord : ∀ v : dualLattice F', ∃ y : ι → 𝓞 K,
      am s • (v : Fin i → K) = ∑ j, am (y j) • e j := by
    intro v
    obtain ⟨y, hy⟩ := hcoordp v
    refine ⟨fun j => y j + if j = j₀ then ∑ l, y l * cc l else 0, ?_⟩
    rw [hy]
    simp only [map_add, add_smul, Finset.sum_add_distrib, apply_ite am, map_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, he₀]
    simp only [e, smul_sub, Finset.sum_sub_distrib, smul_smul, map_sum, map_mul, Finset.sum_smul]
    abel
  have hlmem : ∀ j, (if j = j₀ then am π • e j else e j) ∈ dualLattice F := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [if_true]
      have h2 := (hker ⟨am π • e j, dual_stable F' _ _ (hemem j)⟩).1 (by
        have := hsv π (eL j)
        rw [hρπ, zero_mul] at this
        exact this)
      exact h2
    · simp only [hj, if_false]
      exact (hker (eL j)).1 (hρe j hj)
  let lL : ι → dualLattice F := fun j => ⟨_, hlmem j⟩
  let N : ι → Fin i → k := fun j => σ (lL j)
  have hbmem : ∀ t, (b t : Fin i → K) ∈ dualLattice F' := fun t => by
    rw [hstack t]
    exact (dualLattice F').smul_mem _ (b' t).2
  let bL : T → dualLattice F' := fun t => ⟨b t, hbmem t⟩
  choose yC hyC using fun t => hcoord (b' t)
  choose yD hyD using fun t => hcoord (bL t)
  have hyD0 : ∀ t, yD t j₀ ∈ P := by
    intro t
    have h1 := hρ'sum (yD t) eL ⟨am s • ((bL t : dualLattice F') : Fin i → K), dual_stable F' s _ (bL t).2⟩ (hyD t)
    have hb0 : ρ' (bL t) = 0 := (hker (bL t)).2 (b t).2
    rw [hsv, hb0, mul_zero, Finset.sum_eq_single j₀ (fun j _ hj => by simp [hρe j hj]) (by simp), hρe₀] at h1
    have h2 : ρ (yD t j₀) * lam = 0 := h1.symm
    exact (mul_eq_zero.1 h2).resolve_right hj₀
  choose cD hcD using fun t => hs₁y (yD t j₀) (hyD0 t)
  refine poly K i F F' T b b' k α M ρ ι e j₀ π (s₁ * s) (fun t j => s₁ * yC t j)
    (fun t j => if j = j₀ then cD t else s₁ * yD t j) lam N hei hπ0 hρπ
    (by rw [map_mul]; exact mul_ne_zero hρs₁ hρs0) ?_ ?_ ?_ ?_ d n f hf h0
  · intro t
    rw [map_mul, mul_smul, hyC t, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_smul]
  · intro t
    have hbt : am s • (b t : Fin i → K) = ∑ j, am (yD t j) • e j := hyD t
    rw [map_mul, mul_smul, hbt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj
      simp only [if_true, smul_smul]
      rw [← map_mul, ← map_mul, hcD t, mul_comm π]
    · beta_reduce
      rw [if_neg hj, if_neg hj, map_mul, mul_smul]
  · intro t
    have hv : ((⟨am (s₁ * s) • (b' t : Fin i → K), dual_stable F' _ _ (b' t).2⟩ : dualLattice F') : Fin i → K) =
        ∑ j, am (s₁ * yC t j) • (eL j : Fin i → K) := by
      show am (s₁ * s) • (b' t : Fin i → K) = ∑ j, am (s₁ * yC t j) • e j
      rw [map_mul, mul_smul, hyC t, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_smul]
    have h1 := hρ'sum _ eL _ hv
    rw [hsv, ← hα t, Finset.sum_eq_single j₀ (fun j _ hj => by simp [hρe j hj]) (by simp), hρe₀] at h1
    exact h1
  · intro t
    have hv : ((⟨am (s₁ * s) • (b t : Fin i → K), dual_stable F _ _ (b t).2⟩ : dualLattice F) : Fin i → K) =
        ∑ j, am (if j = j₀ then cD t else s₁ * yD t j) • (lL j : Fin i → K) := by
      show am (s₁ * s) • (b t : Fin i → K) =
        ∑ j, am (if j = j₀ then cD t else s₁ * yD t j) • (if j = j₀ then am π • e j else e j)
      have hbt : am s • (b t : Fin i → K) = ∑ j, am (yD t j) • e j := hyD t
      rw [map_mul, mul_smul, hbt, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = j₀
      · subst hj
        simp only [if_true, smul_smul]
        rw [← map_mul, ← map_mul, hcD t, mul_comm π]
      · beta_reduce
        rw [if_neg hj, if_neg hj, map_mul, mul_smul]
    have h1 := semi_sum ρ (dualLattice F) (dual_stable F) σ hσl _ lL _ hv
    rw [hσl (s₁ * s) (b t) _ rfl, ← hM t] at h1
    exact h1
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
