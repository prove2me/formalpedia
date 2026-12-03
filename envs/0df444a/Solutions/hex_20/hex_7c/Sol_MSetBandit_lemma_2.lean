-- Prove2me | solution 1 for MSetBandit.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:18:12.422145+00:00
-- url     : https://prove2.me/submissions/13526529-108a-409e-8d0d-f3b748225007

import Mathlib
import Definitions.hex_a5.hex_f3.Def_MSetBandit_cov
import Definitions.hex_85.hex_67.Def_MSetBandit_wdist
import Definitions.hex_39.hex_d8.Def_MSetBandit_pinvMat
open Matrix MSetBandit

namespace MSetBanditLemma2Sol

lemma pinv_map_self {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (L : V →ₗ[ℝ] W) (w : V) :
    L (HarmonicGames.Decomposition.pinv L (L w)) = L w := by
  obtain ⟨k, hk, k', hk', rfl⟩ := (LinearMap.ker L).exists_add_mem_mem_orthogonal w
  rw [LinearMap.mem_ker] at hk
  set R := LinearMap.range (L ∘ₗ (LinearMap.ker L)ᗮ.subtype)
  have hmem : L (k + k') ∈ R := ⟨⟨k', hk'⟩, by simp [hk]⟩
  set e := LinearEquiv.ofInjective _ (HarmonicGames.Decomposition.pinv_restrict_injective L)
  have hP : R.orthogonalProjectionOnto (L (k + k')) = ⟨L (k + k'), hmem⟩ :=
    R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩
  have he := congrArg Subtype.val (e.apply_symm_apply ⟨L (k + k'), hmem⟩)
  rw [LinearEquiv.ofInjective_apply] at he
  simp only [HarmonicGames.Decomposition.pinv, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  rw [hP]
  simpa using he

lemma sym_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A) (u w : Fin d → ℝ) :
    u ⬝ᵥ (A *ᵥ w) = (A *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma dot_ind {d m : ℕ} (v : Fin d → ℝ) (x : Action d m) : v ⬝ᵥ ind x = ∑ k ∈ x.1, v k := by
  simp [dotProduct, ind]

lemma sum_ind {d m : ℕ} (x : Action d m) : ∑ i, ind x i = (m : ℝ) := by
  have := dot_ind (fun _ => (1 : ℝ)) x
  simp only [dotProduct, one_mul, Finset.sum_const, x.2, nsmul_eq_mul, mul_one] at this
  exact this

lemma eq_zero_of_dot_ind {d m : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d) (v : Fin d → ℝ)
    (hv : ∀ x : Action d m, v ⬝ᵥ ind x = 0) : v = 0 := by
  have hconst : ∀ i j, v i = v j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have hcard : m - 1 ≤ (Finset.univ \ {i, j} : Finset (Fin d)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hij]
      omega
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
    have hiT : i ∉ T := fun h => by simpa using hT h
    have hjT : j ∉ T := fun h => by simpa using hT h
    have h1 := hv ⟨insert i T, by rw [Finset.card_insert_of_notMem hiT, hTc]; omega⟩
    have h2 := hv ⟨insert j T, by rw [Finset.card_insert_of_notMem hjT, hTc]; omega⟩
    rw [dot_ind, Finset.sum_insert hiT] at h1
    rw [dot_ind, Finset.sum_insert hjT] at h2
    linarith
  have hcard : m ≤ (Finset.univ : Finset (Fin d)).card := by simp; omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
  funext j
  have h := hv ⟨S, hS⟩
  rw [dot_ind, Finset.sum_congr rfl (fun k _ => hconst k j), Finset.sum_const, hS,
    nsmul_eq_mul] at h
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simpa [hm'] using h

theorem lemma_2 {d m : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d) (θ : Fin d → ℝ) :
    (secondMoment (wdist (m := m) θ)).PosDef ∧
    (∀ y : Fin d → ℝ, ∑ i, y i = 0 →
      y ⬝ᵥ ((secondMoment (wdist (m := m) θ))⁻¹ *ᵥ y) = y ⬝ᵥ pinvMat (cov (wdist (m := m) θ)) y) ∧
    (∀ x : Action d m,
      ind x ⬝ᵥ ((secondMoment (wdist (m := m) θ))⁻¹ *ᵥ ind x) =
        1 + (ind x - marg (wdist (m := m) θ)) ⬝ᵥ
          pinvMat (cov (wdist (m := m) θ)) (ind x - marg (wdist (m := m) θ))) := by
  set p := wdist (m := m) θ with hpdef
  set M := secondMoment p with hMdef
  have hne : Nonempty (Action d m) := by
    have hcard : m ≤ (Finset.univ : Finset (Fin d)).card := by simp; omega
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨⟨S, hS⟩⟩
  have hZ : 0 < ∑ y : Action d m, Real.exp (θ ⬝ᵥ ind y) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp_pos : ∀ x, 0 < p x := fun x => div_pos (Real.exp_pos _) hZ
  have hp_sum : ∑ x, p x = 1 := by
    simp only [hpdef, wdist, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hMT : Mᵀ = M := by
    ext i j
    simp [hMdef, secondMoment, mul_comm]
  have quad : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ x, p x * (v ⬝ᵥ ind x) ^ 2 := by
    intro v
    simp only [hMdef, secondMoment, dotProduct, mulVec, of_apply, sq, Finset.mul_sum,
      Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hPD : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by simpa [IsHermitian] using hMT) fun v hv => ?_
    rw [star_trivial, quad]
    have hnn : ∀ x ∈ Finset.univ, 0 ≤ p x * (v ⬝ᵥ ind x) ^ 2 :=
      fun x _ => mul_nonneg (hp_pos x).le (sq_nonneg _)
    rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
    · exact h
    exfalso
    apply hv
    apply eq_zero_of_dot_ind hm hmd
    intro x
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm x (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hp_pos x).ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have hU := hPD.isUnit
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hU
  have hinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hMT]
  have hM1 : M *ᵥ (fun _ => (1 : ℝ)) = (m : ℝ) • marg p := by
    ext i
    simp only [hMdef, secondMoment, mulVec, dotProduct, of_apply, mul_one, Pi.smul_apply,
      smul_eq_mul, marg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_ind]
    ring
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hMinvMu : M⁻¹ *ᵥ marg p = fun _ => 1 / (m : ℝ) := by
    have h1 : M *ᵥ (fun _ => 1 / (m : ℝ)) = marg p := by
      have : (fun _ : Fin d => 1 / (m : ℝ)) = (1 / (m : ℝ)) • (fun _ => (1 : ℝ)) := by
        funext; simp
      rw [this, mulVec_smul, hM1, smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul]
    rw [← h1, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hsum_marg : ∑ i, marg p i = (m : ℝ) := by
    simp only [marg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_ind, ← Finset.sum_mul, hp_sum, one_mul]
  have hmu_y : ∀ y : Fin d → ℝ, ∑ i, y i = 0 → marg p ⬝ᵥ (M⁻¹ *ᵥ y) = 0 := by
    intro y hy
    rw [sym_dot _ hinvT, hMinvMu]
    simp [dotProduct, ← Finset.mul_sum, hy]
  have hcovT : (cov p)ᵀ = cov p := by
    rw [cov, transpose_sub, transpose_vecMulVec, ← hMdef, hMT]
  have part2 : ∀ y : Fin d → ℝ, ∑ i, y i = 0 →
      y ⬝ᵥ (M⁻¹ *ᵥ y) = y ⬝ᵥ pinvMat (cov p) y := by
    intro y hy
    set w := M⁻¹ *ᵥ y with hw
    have hcw : cov p *ᵥ w = y := by
      rw [cov, sub_mulVec, vecMulVec_mulVec, ← hMdef, hw, mulVec_mulVec,
        mul_nonsing_inv _ hdet, one_mulVec, hmu_y y hy]
      simp
    have hu : cov p *ᵥ pinvMat (cov p) y = y := by
      have := congrArg WithLp.ofLp
        (pinv_map_self (Matrix.toEuclideanLin (cov p)) (WithLp.toLp 2 w))
      simpa [pinvMat, toEuclideanLin_apply, hcw] using this
    calc y ⬝ᵥ w = w ⬝ᵥ y := dotProduct_comm _ _
      _ = w ⬝ᵥ (cov p *ᵥ pinvMat (cov p) y) := by rw [hu]
      _ = y ⬝ᵥ pinvMat (cov p) y := by rw [sym_dot _ hcovT, hcw]
  refine ⟨hPD, part2, fun x => ?_⟩
  have hy : ∑ i, (ind x - marg p) i = 0 := by
    simp [Finset.sum_sub_distrib, sum_ind, hsum_marg]
  rw [← part2 _ hy]
  have hx : ind x = (ind x - marg p) + marg p := by abel
  conv_lhs => rw [hx]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hmu_y _ hy, hMinvMu]
  have h1 : marg p ⬝ᵥ (fun _ => 1 / (m : ℝ)) = 1 := by
    simp [dotProduct, ← Finset.sum_mul, hsum_marg, hm0]
  have h2 : (ind x - marg p) ⬝ᵥ (fun _ => 1 / (m : ℝ)) = 0 := by
    simp only [dotProduct, ← Finset.sum_mul]
    rw [hy, zero_mul]
  rw [h1, h2]
  ring

end MSetBanditLemma2Sol

theorem solution {d m : ℕ} (hm : 1 ≤ m) (hmd : m + 1 ≤ d) (θ : Fin d → ℝ) :
    (MSetBandit.secondMoment (MSetBandit.wdist (m := m) θ)).PosDef ∧
    (∀ y : Fin d → ℝ, ∑ i, y i = 0 →
      y ⬝ᵥ ((MSetBandit.secondMoment (MSetBandit.wdist (m := m) θ))⁻¹ *ᵥ y) =
        y ⬝ᵥ MSetBandit.pinvMat (MSetBandit.cov (MSetBandit.wdist (m := m) θ)) y) ∧
    (∀ x : MSetBandit.Action d m,
      MSetBandit.ind x ⬝ᵥ ((MSetBandit.secondMoment (MSetBandit.wdist (m := m) θ))⁻¹ *ᵥ
          MSetBandit.ind x) =
        1 + (MSetBandit.ind x - MSetBandit.marg (MSetBandit.wdist (m := m) θ)) ⬝ᵥ
          MSetBandit.pinvMat (MSetBandit.cov (MSetBandit.wdist (m := m) θ))
            (MSetBandit.ind x - MSetBandit.marg (MSetBandit.wdist (m := m) θ))) :=
  MSetBanditLemma2Sol.lemma_2 hm hmd θ
