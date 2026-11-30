-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_rows_dual_good
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:13.386621+00:00
-- url     : https://prove2.me/submissions/7b52521f-187a-41f3-b346-ac5c7e9c7ae2

import Mathlib
import Definitions.hex_d5.hex_c9.Def_MetricSelfDualCompletion_Completion_Host_FieldCodes
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_05.hex_6a.Def_QEC_Coding_HypergraphProduct_Distance
import Theorems.hex_49.hex_c5.Thm_MetricSelfDualCompletion_Completion_Host_AG_card_pt
import Theorems.hex_42.hex_cc.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_places
import Theorems.hex_d1.hex_dc.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_genus_le
import Theorems.hex_98.hex_f7.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_generation
import Theorems.hex_0f.hex_03.Thm_MetricSelfDualCompletion_Completion_Host_AG_ag_orthogonality
import Theorems.hex_89.hex_6f.Thm_QEC_Coding_AlgebraicGeometry_agEvaluation_dual_distance_of_constantAlgebra_eq
import Theorems.hex_ee.hex_f0.Thm_QEC_Coding_AlgebraicGeometry_isFullConstantField_of_rationalPlace
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open MetricSelfDualCompletion.Completion.Host MetricSelfDualCompletion.Completion.Host.AG
namespace MASketch
theorem emd_le_weight {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq F256]
    (C : LinearCode F256 ι) (x : ι → F256) (hx : x ∈ C.carrier) (hne : x ≠ 0) :
    HypergraphProduct.extendedMinimumDistance C ≤ (HammingWeight x : WithTop ℕ) := by
  classical
  unfold HypergraphProduct.extendedMinimumDistance HypergraphProduct.finitePredicateMinimum
  refine le_trans (Finset.inf_le (Finset.mem_univ x)) ?_
  rw [if_pos ⟨hx, hne⟩]
theorem weight_eq {ι : Type} [Fintype ι] [DecidableEq F256] (x : ι → F256) :
    HammingWeight x = hammingNorm x := by
  unfold HammingWeight hammingSupport hammingNorm
  congr 1
theorem norm_mul_eq {ι : Type} [Fintype ι] [DecidableEq F256] (v x : ι → F256)
    (hv : ∀ i, v i ≠ 0) : hammingNorm (fun i => v i * x i) = hammingNorm x := by
  unfold hammingNorm
  congr 1
  ext i
  simp [hv i]
end MASketch
open MASketch in
theorem solution (h : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Pt h) = 240 * 16 ^ h ∧
      HasMinDistK (agCode h) ((1 / 5 : ℝ) * (240 * 16 ^ h : ℕ)) ∧
      HasMinDistK (codeDualK (agCode h)) ((1 / 5 : ℝ) * (240 * 16 ^ h : ℕ)) := by
  classical
  have hcard := card_pt h
  obtain ⟨Q, hQinj, hQ⟩ := ag_places h
  have hNE : Nonempty (Pt h) := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  haveI : Nonempty (Pt h) := hNE
  haveI hfull : @IsFullConstantField F256 (SourceField h) _ _
      (@AffinePlace.constantAlgebra F256 (SourceField h) _ _ (agPolyAlgebra h)) := by
    rw [agDirectConstant_eq h]
    exact isFullConstantField_of_rationalPlace (Q hNE.some)
  have hgen := ag_genus_le h
  have hval : (1 / 5 : ℝ) * ((240 * 16 ^ h : ℕ) : ℝ) = ((48 * 16 ^ h : ℕ) : ℝ) := by
    push_cast; ring
  have key : ∀ (G : Divisor (GlobalPlace F256 (SourceField h)))
      (hG : ∀ P, G (Q P).place = 0),
      (80 * 16 ^ h : ℤ) ≤ Divisor.degree GlobalPlace.residueDegree G →
      Divisor.degree GlobalPlace.residueDegree G ≤ 119 * 16 ^ h →
      ∀ y ∈ (agEvaluationCode G Q hG).dual.carrier, y ≠ 0 →
        ((48 * 16 ^ h : ℕ) : ℝ) ≤ (hammingNorm y : ℝ) := by
    intro G hG h1 h2 y hy hne
    have hg : (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ) ≤ 16 * 16 ^ h := by
      exact_mod_cast hgen
    have hpos : (0 : ℤ) < 16 ^ h := by positivity
    have hb := agEvaluation_dual_distance_of_constantAlgebra_eq F256 (SourceField h)
      (agDirectConstant_eq h).symm G Q hQinj hG (by linarith)
      (by rw [hcard]; push_cast; linarith)
    have h3 := le_trans hb (emd_le_weight _ y hy hne)
    have h4 := WithTop.coe_le_coe.mp h3
    have h5 := Int.self_le_toNat (Divisor.degree GlobalPlace.residueDegree G + 2 -
      2 * (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ))
    have h6 : ((Int.toNat (Divisor.degree GlobalPlace.residueDegree G + 2 -
        2 * (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ)) : ℕ) : ℤ) ≤
        (HammingWeight y : ℤ) := by exact_mod_cast h4
    have h7 : ((48 * 16 ^ h : ℕ) : ℤ) ≤ (HammingWeight y : ℤ) := by
      push_cast; linarith
    rw [← weight_eq]
    exact_mod_cast h7
  refine ⟨hcard, ?_, ?_⟩
  · 
    obtain ⟨G, hG, h1, h2, v, hv, horth⟩ := ag_orthogonality h Q hQ
    have hsum0 : ∀ x ∈ agCode h, ∀ f : GlobalPlace.riemannRochSubmodule G,
        ∑ P, v P * x P * agEvaluationLinearMap G Q hG f P = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨ρ, rfl⟩ := hy
        exact fun f => horth f ρ
      | zero => intro f; simp
      | add y z _ _ hy hz =>
        intro f
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, hy f, hz f, add_zero]
      | smul a y _ hy =>
        intro f
        have := hy f
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ P, v P * (a * y P) * agEvaluationLinearMap G Q hG f P
            = a * ∑ P, v P * y P * agEvaluationLinearMap G Q hG f P := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = 0 := by rw [this, mul_zero]
    intro x hx hne
    rw [hval]
    have hsum := hsum0 x hx
    have hmem : (fun P => v P * x P) ∈ (agEvaluationCode G Q hG).dual.carrier := by
      rw [LinearCode.mem_dual]
      intro c hc
      obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
      rw [wordPairing_apply]
      exact hsum f
    have hne' : (fun P => v P * x P) ≠ 0 := by
      intro h0
      apply hne
      funext P
      have := congrFun h0 P
      simpa [hv P] using this
    have := key G hG h1 h2 _ hmem hne'
    rwa [norm_mul_eq v x hv] at this
  · 
    obtain ⟨G, hG, h1, h2, hsub⟩ := ag_generation h Q hQ
    intro y hy hne
    rw [hval]
    apply key G hG h1 h2 y _ hne
    rw [LinearCode.mem_dual]
    intro c hc
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
    rw [wordPairing_apply, dotProduct_comm]
    exact hy _ (hsub f)
