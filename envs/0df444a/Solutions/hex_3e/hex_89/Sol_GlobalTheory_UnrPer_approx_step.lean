-- Prove2me | solution 1 for GlobalTheory.UnrPer.approx_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:25.495584+00:00
-- url     : https://prove2.me/submissions/7d60f652-efac-441b-bc77-27ef2ed9867b

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
import Theorems.hex_5d.hex_d1.Thm_GlobalTheory_UnrPer_Dv_mul_right
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_UnrPer_Dv_smul
import Theorems.hex_c6.hex_e1.Thm_GlobalTheory_UnrPer_act_apply
import Theorems.hex_e9.hex_1e.Thm_GlobalTheory_UnrPer_act_mul_apply
import Theorems.hex_dc.hex_f5.Thm_GlobalTheory_UnramifiedCrys_exists_coboundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.UnrPer
open GlobalTheory.UnramifiedCrys
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {R : Type} [CommRing R] [IsDomain R] [CharP R p]
  [PerfectRing R p] (ρ : G →* (R ≃+* R)) {n : Type} [Fintype n] [DecidableEq n]
theorem solution
    (hopen : ∀ (y : R) (m : ℕ), 0 < m → y ^ p ^ m = y → ∀ᶠ g in 𝓝 (1 : G), ρ g y = y)
    (A : G → Matrix n n (WittVector p R)) (hA : ∀ g h, A (g * h) = A g * act ρ g (A h))
    (h1 : ∀ g, Dv p 1 (A g - 1)) (hJ : ∀ N, ∀ᶠ g in 𝓝ˢ (Jset p ρ), Dv p N (A g - 1))
    (N : ℕ) (Q : Matrix n n (WittVector p R)) (hQ : ∀ᶠ g in 𝓝ˢ (Jset p ρ), act ρ g Q = Q)
    (hE : ∀ g, Dv p N (A g * act ρ g Q - Q)) :
    ∃ Q' : Matrix n n (WittVector p R), Dv p N (Q - Q') ∧ (∀ᶠ g in 𝓝ˢ (Jset p ρ), act ρ g Q' = Q') ∧
      ∀ g, Dv p (N + 1) (A g * act ρ g Q' - Q') := by
  have hp0 : (p : WittVector p R) ^ N ≠ 0 := pow_ne_zero _ (WittVector.p_nonzero p R)
  have cc0 : ∀ x : WittVector p R, (p : WittVector p R) ∣ x → x.coeff 0 = 0 := fun x hx =>
    (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).1 (Ideal.mem_span_singleton.2 hx)
  have ccA : ∀ g (Y : Matrix n n (WittVector p R)) i j, ((A g * Y) i j).coeff 0 = (Y i j).coeff 0 := by
    intro g Y i j
    have e : (A g * Y) i j = Y i j + ((A g - 1) * Y) i j := by rw [sub_mul, one_mul]; simp
    have h2 := Dv_mul_right Y (h1 g) i j
    rw [pow_one] at h2
    rw [e, ← WittVector.constantCoeff_apply, map_add, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, cc0 _ h2, add_zero]
  have hD : ∀ g, ∃ D : Matrix n n (WittVector p R), A g * act ρ g Q - Q = (p : WittVector p R) ^ N • D :=
    fun g => ⟨Matrix.of fun i j => (hE g i j).choose, by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (hE g i j).choose_spec⟩
  choose D hD using hD
  have hact_smul : ∀ g (X : Matrix n n (WittVector p R)),
      act ρ g ((p : WittVector p R) ^ N • X) = (p : WittVector p R) ^ N • act ρ g X := by
    intro g X
    ext i j
    simp only [act_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
  have hcoc : ∀ g h, D (g * h) = D g + A g * act ρ g (D h) := by
    intro g h
    have e1 : A (g * h) * act ρ (g * h) Q - Q =
        (A g * act ρ g Q - Q) + A g * act ρ g (A h * act ρ h Q - Q) := by
      rw [hA, act_mul_apply, map_sub, map_mul]; noncomm_ring
    rw [hD, hD, hD, hact_smul, Matrix.mul_smul, ← smul_add] at e1
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hp0 this
  have hec : ∀ g h i j, (D (g * h) i j).coeff 0 = (D g i j).coeff 0 + ρ g ((D h i j).coeff 0) := by
    intro g h i j
    rw [hcoc, Matrix.add_apply, ← WittVector.constantCoeff_apply, map_add, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, ccA, act_apply, WittVector.map_coeff]
    rfl
  have hnear : ∀ᶠ g in 𝓝ˢ (Jset p ρ), ∀ i j, (D g i j).coeff 0 = 0 := by
    filter_upwards [hQ, hJ (N + 1)] with g hg hg'
    intro i j
    have e : A g * act ρ g Q - Q = (A g - 1) * Q := by rw [hg, sub_mul, one_mul]
    have h2 := Dv_mul_right Q hg' i j
    rw [← e, hD] at h2
    simp only [Matrix.smul_apply, smul_eq_mul, pow_succ] at h2
    exact cc0 _ ((mul_dvd_mul_iff_left hp0).1 h2)
  have hβ : ∀ i j, ∃ β : R, ∀ g, (D g i j).coeff 0 = ρ g β - β := fun i j =>
    exists_coboundary ρ hopen (fun g => (D g i j).coeff 0) (fun g h => hec g h i j)
      (hnear.mono fun g hg => hg i j)
  choose β hβ using hβ
  let T : Matrix n n (WittVector p R) := Matrix.of fun i j => WittVector.teichmuller p (β i j)
  refine ⟨Q - (p : WittVector p R) ^ N • T, ?_, ?_, fun g => ?_⟩
  · rw [sub_sub_cancel]; exact Dv_smul N T
  · filter_upwards [hQ, hnear] with g hg hg'
    have hT : act ρ g T = T := by
      refine Matrix.ext fun i j => ?_
      have := hβ i j g
      rw [hg' i j] at this
      simp only [act_apply, T, Matrix.of_apply, WittVector.map_teichmuller]
      rw [show (ρ g).toRingHom (β i j) = β i j from sub_eq_zero.1 this.symm]
    rw [map_sub, hact_smul, hg, hT]
  · have e : A g * act ρ g (Q - (p : WittVector p R) ^ N • T) - (Q - (p : WittVector p R) ^ N • T) =
        (p : WittVector p R) ^ N • (D g - (A g * act ρ g T - T)) := by
      rw [map_sub, hact_smul, mul_sub, Matrix.mul_smul, smul_sub, smul_sub, ← hD]; abel
    rw [e]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, pow_succ]
    refine mul_dvd_mul_left _ ?_
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    rw [Matrix.sub_apply, Matrix.sub_apply, ← WittVector.constantCoeff_apply, map_sub, map_sub,
      WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, ccA,
      act_apply, hβ i j g]
    simp [T, WittVector.map_teichmuller, WittVector.teichmuller_coeff_zero]
