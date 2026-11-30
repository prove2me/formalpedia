-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_laurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:49.536775+00:00
-- url     : https://prove2.me/submissions/51e03f6a-a37b-4eac-9675-14391305acca

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_ad.hex_f0.Thm_GroundTheory_Automorphic_GodementJacquet_mem_of_isLeviSchwartz
import Theorems.hex_1a.hex_b0.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_leviIntegrand
import Theorems.hex_c6.hex_7c.Thm_GroundTheory_Automorphic_GodementJacquet_integral_indicator_eq_zero
import Theorems.hex_97.hex_0d.Thm_GroundTheory_Automorphic_GodementJacquet_eval_laurent_sum
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_73.hex_e9.Thm_GroundTheory_Automorphic_GodementJacquet_IsLeviSchwartz_exists_bound
import Theorems.hex_60.hex_62.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_eq_qs_zpow
import Theorems.hex_d1.hex_d1.Thm_GroundTheory_Automorphic_GodementJacquet_exists_block_small
import Theorems.hex_1e.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_blockOrds
import Theorems.hex_21.hex_e0.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_eq_sum_blockOrd
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_01.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockSize_pos
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (hc : IsCuspidal σ) (θ : levi F n β →* ℝ≥0)
    (hθ : Continuous θ) (μ : Measure (levi F n β)) [μ.IsHaarMeasure]
    {Ψ : Matrix (Fin n) (Fin n) F → ℂ} (hΨ : IsLeviSchwartz β Ψ)
    (hvan : ∀ b, blockSize β b = 1 → ∃ t : ℤ, ∀ X : Matrix (Fin n) (Fin n) F,
      (∀ i j, β i ≠ β j → X i j = 0) → BlockSmall b t X → Ψ X = 0)
    (w : W) {ℓ : Module.Dual ℂ W} (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) {s₀ : ℝ}
    (hconv : ∀ s : ℂ, s₀ < s.re → ∀ (w' : W) (k : Set.range β → ℤ),
      ∫⁻ m, {m : levi F n β | ∀ b, k b ≤ blockOrd F b m}.indicator
        (fun m => ‖coeffIntegrand σ θ w' ℓ s m‖ₑ) m ∂μ < ⊤) :
    ∃ (N : ℕ) (P : ℂ[X]), ∀ s : ℂ, s₀ < s.re →
      ∫ m, leviIntegrand σ θ Ψ w ℓ s m ∂μ = P.eval (qs F s) / qs F s ^ N := by
  classical
  obtain ⟨Ns, hNs⟩ := exists_block_small hσ hc w hℓ
  obtain ⟨C, hC⟩ := hΨ.exists_bound
  obtain ⟨r, A, hinv, hsupp⟩ := id hΨ
  choose! t ht using hvan
  set T : Set.range β → ℤ := fun b => (blockSize β b : ℤ) * ((r : ℤ) + Ns) with hT
  set nonB1 : Finset (Set.range β) := Finset.univ.filter fun b => blockSize β b ≠ 1 with hnonB1
  let Q : Finset (Set.range β) → Set (levi F n β) := fun S => {m | ∀ b ∈ S, blockOrd F b m < T b}
  have hQm : ∀ S, MeasurableSet (Q S) := fun S =>
    measurableSet_blockOrds (fun v => ∀ b ∈ S, v b < T b)

  have hcut : ∀ s : ℂ, s₀ < s.re → ∀ S : Finset (Set.range β), S ⊆ nonB1 →
      ∫ m, leviIntegrand σ θ Ψ w ℓ s m ∂μ = ∫ m, (Q S).indicator (leviIntegrand σ θ Ψ w ℓ s) m ∂μ := by
    intro s hs S
    have hint := integrable_leviIntegrand hσ θ hθ hΨ w ℓ s (hconv s hs w)
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have : Q ∅ = Set.univ := by ext m; simp [Q]
      rw [this, Set.indicator_univ]
    | insert b S hb ih =>
      intro hsub
      rw [ih ((Finset.subset_insert b S).trans hsub)]
      have hb2 : 2 ≤ blockSize β b := by
        have h1 := (Finset.mem_filter.1 (hsub (Finset.mem_insert_self b S))).2
        have h2 := blockSize_pos β b
        omega
      let R : Set (levi F n β) :=
        {m | (fun v : Set.range β → ℤ => (∀ b' ∈ S, v b' < T b') ∧ T b ≤ v b)
          fun b' => blockOrd F b' m}
      have hRm : MeasurableSet R :=
        measurableSet_blockOrds (fun v => (∀ b' ∈ S, v b' < T b') ∧ T b ≤ v b)
      have hpt : (Q S).indicator (leviIntegrand σ θ Ψ w ℓ s) =
          (Q (insert b S)).indicator (leviIntegrand σ θ Ψ w ℓ s) +
            R.indicator (leviIntegrand σ θ Ψ w ℓ s) := by
        funext m
        simp only [Pi.add_apply, Set.indicator, Q, R, Set.mem_ofPred_eq, Finset.mem_insert]
        by_cases h1 : ∀ b' ∈ S, blockOrd F b' m < T b'
        · by_cases h2 : blockOrd F b m < T b
          · have : ∀ b', b' = b ∨ b' ∈ S → blockOrd F b' m < T b' := by
              rintro b' (rfl | h)
              · exact h2
              · exact h1 b' h
            rw [if_pos h1, if_pos this, if_neg (fun h => absurd h.2 (not_le.2 h2)), add_zero]
          · rw [if_pos h1, if_neg (fun h => h2 (h b (Or.inl rfl))), if_pos ⟨h1, not_lt.1 h2⟩,
              zero_add]
        · rw [if_neg h1, if_neg (fun h => h1 fun b' hb' => h b' (Or.inr hb')),
            if_neg (fun h => h1 h.1), add_zero]
      rw [hpt]
      simp only [Pi.add_apply]
      rw [integral_add (hint.indicator (hQm _)) (hint.indicator hRm)]
      have hzero := integral_indicator_eq_zero hσ hc θ hθ μ hinv hsupp (le_max_right C 0)
        (fun X hX => (hC X hX).trans (le_max_left _ _)) w ℓ hNs s (hconv s hs) hb2
        (fun v => (∀ b' ∈ S, v b' < T b') ∧ T b ≤ v b) (fun v hv => hv.2)
      rw [hzero, add_zero]

  set K₀ : ℤ := -∑ b, (blockSize β b : ℤ) * A with hK₀
  set V : Set.range β → ℤ := fun b => max (T b) ((blockSize β b : ℤ) * (t b + Ns)) with hV
  set K₁ : ℤ := ∑ b, (V b - 1) with hK₁
  have hK₀0 : K₀ ≤ 0 := by
    rw [hK₀, neg_nonpos]
    exact Finset.sum_nonneg fun b _ => by positivity
  let e : levi F n β → ℂ := fun m =>
    Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * (θ m : ℂ) * ℓ (σ m w)
  let Qk : ℤ → Set (levi F n β) := fun k =>
    {m | (fun v : Set.range β → ℤ => (∀ b ∈ nonB1, v b < T b) ∧ ∑ b, v b = k)
      fun b => blockOrd F b m}
  have hQkm : ∀ k, MeasurableSet (Qk k) := fun k =>
    measurableSet_blockOrds (fun v => (∀ b ∈ nonB1, v b < T b) ∧ ∑ b, v b = k)
  let a : ℤ → ℂ := fun k => ∫ m, (Qk k).indicator e m ∂μ
  refine ⟨(-K₀).toNat, ∑ k ∈ Finset.Icc K₀ K₁, Polynomial.C (a k) *
    Polynomial.X ^ (k - K₀).toNat, fun s hs => ?_⟩
  rw [eval_laurent_sum (qs_ne_zero s) hK₀0 _ (fun k hk => (Finset.mem_Icc.1 hk).1),
    hcut s hs nonB1 le_rfl]
  have hint := integrable_leviIntegrand hσ θ hθ hΨ w ℓ s (hconv s hs w)

  have hrange : ∀ m ∈ Q nonB1, leviIntegrand σ θ Ψ w ℓ s m ≠ 0 →
      K₀ ≤ ordDet (m : GL (Fin n) F) ∧ ordDet (m : GL (Fin n) F) ≤ K₁ := by
    intro m hm h0
    have hΨ0 : Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ≠ 0 := fun h => h0 (by
      simp [leviIntegrand, h])
    have hℓ0 : ℓ (σ m w) ≠ 0 := fun h => h0 (by simp [leviIntegrand, h])
    have hlow := mem_of_isLeviSchwartz hsupp hΨ0
    rw [ordDet_eq_sum_blockOrd]
    constructor
    · rw [hK₀, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun b _ => hlow b
    · refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb1 : blockSize β b = 1
      · by_contra hcon
        have hge : (blockSize β b : ℤ) * (t b + Ns) ≤ blockOrd F b m := by
          have := le_max_right (T b) ((blockSize β b : ℤ) * (t b + Ns))
          simp only [hV] at hcon
          linarith
        exact hΨ0 (ht b hb1 _ (mem_levi.1 m.2) fun i j hi => hNs m hℓ0 b (t b) hge i j hi)
      · have := hm b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb1⟩)
        have := le_max_left (T b) ((blockSize β b : ℤ) * (t b + Ns))
        simp only [hV]
        linarith

  have hpt : ∀ m, (Q nonB1).indicator (leviIntegrand σ θ Ψ w ℓ s) m =
      ∑ k ∈ Finset.Icc K₀ K₁, qs F s ^ k * (Qk k).indicator e m := by
    intro m
    have hQk : ∀ k, m ∈ Qk k ↔ m ∈ Q nonB1 ∧ ordDet (m : GL (Fin n) F) = k := by
      intro k
      simp only [Qk, Q, Set.mem_ofPred_eq, ordDet_eq_sum_blockOrd]
    have hval : leviIntegrand σ θ Ψ w ℓ s m =
        qs F s ^ ordDet (m : GL (Fin n) F) * e m := by
      simp only [leviIntegrand, e, detPow_eq_qs_zpow]
      ring
    have hterm : ∀ k, qs F s ^ k * (Qk k).indicator e m =
        if k = ordDet (m : GL (Fin n) F) then (Q nonB1).indicator (leviIntegrand σ θ Ψ w ℓ s) m
          else 0 := by
      intro k
      by_cases hk : k = ordDet (m : GL (Fin n) F)
      · rw [if_pos hk]
        by_cases hm : m ∈ Q nonB1
        · rw [Set.indicator_of_mem ((hQk k).2 ⟨hm, hk.symm⟩), Set.indicator_of_mem hm, hval, hk]
        · rw [Set.indicator_of_notMem (fun h => hm ((hQk k).1 h).1), Set.indicator_of_notMem hm,
            mul_zero]
      · rw [if_neg hk, Set.indicator_of_notMem (fun h => hk ((hQk k).1 h).2.symm), mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · by_cases hm : m ∈ Q nonB1
      · rw [Set.indicator_of_mem hm]
        by_contra h0
        exact hmem (Finset.mem_Icc.2 (hrange m hm h0))
      · rw [Set.indicator_of_notMem hm]
  have hintk : ∀ k, Integrable ((Qk k).indicator e) μ := by
    intro k
    have heq : (Qk k).indicator e =
        fun m => (qs F s ^ k)⁻¹ * (Qk k).indicator (leviIntegrand σ θ Ψ w ℓ s) m := by
      funext m
      by_cases hm : m ∈ Qk k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        have hk : ordDet (m : GL (Fin n) F) = k := by
          have := hm.2
          rw [ordDet_eq_sum_blockOrd]
          exact this
        simp only [leviIntegrand, e, detPow_eq_qs_zpow, hk]
        field_simp [zpow_ne_zero k (qs_ne_zero s)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    rw [heq]
    exact (hint.indicator (hQkm k)).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun k _ => (hintk k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, mul_comm]
end GroundTheory.Automorphic.GodementJacquet
