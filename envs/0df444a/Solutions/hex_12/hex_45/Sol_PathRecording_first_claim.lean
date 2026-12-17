-- Prove2me | solution 1 for PathRecording.first_claim
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:33:52.596018+00:00
-- url     : https://prove2.me/submissions/925f8ffd-3d76-414e-93ef-57dfec49aa9d

import Mathlib
import Definitions.hex_fb.hex_f5.Def_PathRecording_fourier
import Definitions.hex_0d.hex_b0.Def_PathRecording_pathOracle
import Theorems.hex_ab.hex_01.Thm_PathRecording_claim_5_6
import Theorems.hex_b1.hex_bb.Thm_PathRecording_lemma_3_8

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open PathRecording
open Matrix MeasureTheory
open scoped InnerProductSpace Kronecker ComplexOrder

section aux

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma dS_mul_dSH : S.doubleSchur * S.doubleSchurᴴ = 1 := by
  unfold SchurWeylData.doubleSchur
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, S.schur_coisometry]
  have h2 : S.schur.map star * (S.schur.map star)ᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun S.schur_coisometry i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
    have e : ∑ k, star (S.schur i k) * star (star (S.schur j k)) =
        star (∑ k, S.schur i k * star (S.schur j k)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star]
      ring
    rw [e, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h2, Matrix.one_kronecker_one]

/-- The diagonal weight attached to a label function. -/
private def dg (f : S.ι → ℂ) : S.SchurIdx × S.SchurIdx → ℂ :=
  fun p => if p.1.1 = p.2.1 then f p.1.1 else 0

private lemma blockProj2_eq (l : S.ι) : S.blockProj2 l = S.doubleSchurᴴ *
    diagonal (fun p : S.SchurIdx × S.SchurIdx => if p.1.1 = l ∧ p.2.1 = l then (1 : ℂ) else 0) *
    S.doubleSchur := by
  unfold SchurWeylData.blockProj2 SchurWeylData.blockProjHat
  congr 2
  rw [Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  by_cases h1 : p.1.1 = l <;> by_cases h2 : p.2.1 = l <;> simp [h1, h2]

private lemma sum_smul_blockProj2 (c : S.ι → ℂ) :
    ∑ l, c l • S.blockProj2 l = S.doubleSchurᴴ * diagonal (dg S c) * S.doubleSchur := by
  have key : ∑ l, c l • diagonal (fun p : S.SchurIdx × S.SchurIdx =>
      if p.1.1 = l ∧ p.2.1 = l then (1 : ℂ) else 0) = diagonal (dg S c) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, dg]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      by_cases h : p.1.1 = p.2.1
      · rw [if_pos h, Finset.sum_eq_single p.1.1]
        · simp [h]
        · intro b _ hb
          have : ¬ (p.1.1 = b ∧ p.2.1 = b) := fun hh => hb hh.1.symm
          simp [this]
        · simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro l _
        have : ¬ (p.1.1 = l ∧ p.2.1 = l) := fun hh => h (hh.1.trans hh.2.symm)
        simp [this]
    · simp [hpq]
  simp_rw [blockProj2_eq]
  rw [← key, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma conj_mul_conj (a b : S.SchurIdx × S.SchurIdx → ℂ) :
    (S.doubleSchurᴴ * diagonal a * S.doubleSchur) * (S.doubleSchurᴴ * diagonal b * S.doubleSchur) =
      S.doubleSchurᴴ * diagonal (fun p => a p * b p) * S.doubleSchur := by
  calc (S.doubleSchurᴴ * diagonal a * S.doubleSchur) * (S.doubleSchurᴴ * diagonal b * S.doubleSchur)
      = S.doubleSchurᴴ * diagonal a * (S.doubleSchur * S.doubleSchurᴴ) * diagonal b *
          S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * diagonal (fun p => a p * b p) * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, Matrix.mul_assoc (S.doubleSchurᴴ),
            Matrix.diagonal_mul_diagonal]

private lemma reweight_eq : S.reweight = S.doubleSchurᴴ *
    diagonal (dg S fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) * S.doubleSchur := by
  unfold SchurWeylData.reweight
  exact sum_smul_blockProj2 S _

private lemma reweightPlus_eq : S.reweightPlus = S.doubleSchurᴴ *
    diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) * S.doubleSchur := by
  unfold SchurWeylData.reweightPlus
  exact sum_smul_blockProj2 S _

private lemma projDiag_eq : S.projDiag = S.doubleSchurᴴ * diagonal (dg S fun _ => 1) * S.doubleSchur := by
  unfold SchurWeylData.projDiag
  rw [← sum_smul_blockProj2]
  simp

private lemma sqrt_prod (p : S.SchurIdx × S.SchurIdx) :
    dg S (fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) p *
      dg S (fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) p = dg S (fun _ => 1) p := by
  unfold dg
  split_ifs with h
  · have hG : (0 : ℝ) < S.dG p.1.1 := by exact_mod_cast p.1.2.1.pos
    have hA : (0 : ℝ) < S.dA p.1.1 := by exact_mod_cast S.dA_pos p.1.1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hG.le hA.le)]
    rw [div_mul_div_comm, mul_comm (S.dG p.1.1 : ℝ), div_self (by positivity)]
    simp
  · simp

private lemma sqrt_prod' (p : S.SchurIdx × S.SchurIdx) :
    dg S (fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) p *
      dg S (fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) p = dg S (fun _ => 1) p := by
  rw [mul_comm]; exact sqrt_prod S p

private lemma rP_mul_r : S.reweightPlus * S.reweight = S.projDiag := by
  rw [reweightPlus_eq, reweight_eq, conj_mul_conj, projDiag_eq, funext (sqrt_prod S)]

private lemma r_mul_rP : S.reweight * S.reweightPlus = S.projDiag := by
  rw [reweightPlus_eq, reweight_eq, conj_mul_conj, projDiag_eq, funext (sqrt_prod' S)]

/-- `Ω̂ · diag(dg f) = diag(dg f) · Ω̂`, both equal to `Ω̂_{ab} f(λ_a)`. -/
private lemma epr_mul_diag (f : S.ι → ℂ) :
    S.eprProjHat * diagonal (dg S f) = Matrix.of fun a b => S.eprProjHat a b * f a.1.1 := by
  ext a b
  rw [Matrix.mul_diagonal]
  simp only [SchurWeylData.eprProjHat, Matrix.of_apply, dg]
  split_ifs with h1 h2
  · rw [← h1.2.2.1]
  · exact absurd h1.2.1 h2
  · simp
  · simp

private lemma diag_mul_epr (f : S.ι → ℂ) :
    diagonal (dg S f) * S.eprProjHat = Matrix.of fun a b => S.eprProjHat a b * f a.1.1 := by
  ext a b
  rw [Matrix.diagonal_mul]
  simp only [SchurWeylData.eprProjHat, Matrix.of_apply, dg]
  split_ifs with h1 h2 h2
  · ring
  · simp
  · exact absurd h2.1 h1
  · simp

private lemma omega_rP_comm : S.omega * S.reweightPlus = S.reweightPlus * S.omega := by
  rw [reweightPlus_eq]
  unfold SchurWeylData.omega
  calc S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur *
        (S.doubleSchurᴴ * diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) *
          S.doubleSchur)
      = S.doubleSchurᴴ * (S.eprProjHat * (S.doubleSchur * S.doubleSchurᴴ) *
          diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ))) *
          S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * (diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) *
          (S.doubleSchur * S.doubleSchurᴴ) * S.eprProjHat) * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, Matrix.mul_one, epr_mul_diag, diag_mul_epr]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma projDiag_omega : S.projDiag * S.omega = S.omega := by
  rw [projDiag_eq]
  unfold SchurWeylData.omega
  calc S.doubleSchurᴴ * diagonal (dg S fun _ => 1) * S.doubleSchur *
        (S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur)
      = S.doubleSchurᴴ * (diagonal (dg S fun _ => 1) * (S.doubleSchur * S.doubleSchurᴴ) *
          S.eprProjHat) * S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, diag_mul_epr]
          congr 2
          ext a b
          simp

end aux

section epr

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

/-- The double Schur index `|λ,X,T⟩ ⊗ |λ,Y,T⟩` attached to `(λ, X, Y)` and `T`. -/
private def emb (b : S.TabIdx) (T : Fin (S.dA b.1)) : S.SchurIdx × S.SchurIdx :=
  (⟨b.1, (b.2.1, T)⟩, ⟨b.1, (b.2.2, T)⟩)

private lemma tab_ext (b b' : S.TabIdx) :
    (b.1 = b'.1 ∧ (b.2.1 : ℕ) = b'.2.1 ∧ (b.2.2 : ℕ) = b'.2.2) ↔ b = b' := by
  constructor
  · rcases b with ⟨m, Y1, Y2⟩
    rcases b' with ⟨m', Y1', Y2'⟩
    rintro ⟨h0, h1, h2⟩
    simp only at h0 h1 h2
    subst h0
    rw [Fin.ext h1, Fin.ext h2]
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩

private lemma supp_iff (a : S.SchurIdx × S.SchurIdx) (b : S.TabIdx) :
    (a.1.1 = b.1 ∧ a.2.1 = b.1 ∧ (a.1.2.1 : ℕ) = b.2.1 ∧ (a.2.2.1 : ℕ) = b.2.2 ∧
      (a.1.2.2 : ℕ) = a.2.2.2) ↔ ∃ T, a = emb S b T := by
  constructor
  · rcases a with ⟨⟨l1, X1, T1⟩, ⟨l2, X2, T2⟩⟩
    rcases b with ⟨m, Y1, Y2⟩
    rintro ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    subst h1
    subst h2
    refine ⟨T1, ?_⟩
    simp only [emb]
    rw [Fin.ext h3, Fin.ext h4, Fin.ext h5.symm]
  · rintro ⟨T, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma epr_emb (b b' : S.TabIdx) (T : Fin (S.dA b.1)) :
    S.eprIsometry (emb S b T) b' =
      if b = b' then ((Real.sqrt (S.dA b.1 : ℝ) : ℝ) : ℂ)⁻¹ else 0 := by
  unfold SchurWeylData.eprIsometry
  simp only [Matrix.of_apply, emb]
  by_cases h : b = b'
  · subst h; simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, -, h3, h4, -⟩
    exact h ((tab_ext S b b').1 ⟨h1, h3, h4⟩)

private lemma epr_zero (a : S.SchurIdx × S.SchurIdx) (b : S.TabIdx) (h : ¬ ∃ T, a = emb S b T) :
    S.eprIsometry a b = 0 := by
  unfold SchurWeylData.eprIsometry
  simp only [Matrix.of_apply]
  rw [if_neg]
  intro hc
  exact h ((supp_iff S a b).1 hc)

private lemma emb_inj (b : S.TabIdx) : Function.Injective (emb S b) := by
  intro T T' h
  have := congrArg (fun p : S.SchurIdx × S.SchurIdx => (p.1.2.2 : ℕ)) h
  simp only [emb] at this
  exact Fin.ext this

private lemma coef_sq (n : ℕ) (hn : 0 < n) :
    star (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ = ((n : ℂ))⁻¹ := by
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [show star (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) = ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ by
    simp [Complex.conj_ofReal]]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

private lemma eprH_epr : S.eprIsometryᴴ * S.eprIsometry = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb S b)))]
  · rw [Finset.sum_image (fun x _ y _ hxy => emb_inj S b hxy)]
    simp only [epr_emb, if_true]
    by_cases h : b = b'
    · subst h
      simp only [if_true, Matrix.one_apply_eq]
      rw [coef_sq _ (S.dA_pos b.1), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have : (S.dA b.1 : ℂ) ≠ 0 := by exact_mod_cast (S.dA_pos b.1).ne'
      field_simp
    · simp [h, Matrix.one_apply_ne h]
  · intro a _ ha
    have : ¬ ∃ T, a = emb S b T := by
      rintro ⟨T, rfl⟩
      exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ T))
    rw [epr_zero S a b this]
    simp

private lemma epr_eprH : S.eprIsometry * S.eprIsometryᴴ = S.eprProjHat := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  by_cases ha : ∃ b T, a = emb S b T
  · obtain ⟨b, T, rfl⟩ := ha
    rw [Finset.sum_eq_single b]
    · rw [epr_emb, if_pos rfl]
      unfold SchurWeylData.eprIsometry SchurWeylData.eprProjHat
      simp only [Matrix.of_apply]
      by_cases hc : a'.1.1 = b.1 ∧ a'.2.1 = b.1 ∧ (a'.1.2.1 : ℕ) = b.2.1 ∧
          (a'.2.2.1 : ℕ) = b.2.2 ∧ (a'.1.2.2 : ℕ) = a'.2.2.2
      · rw [if_pos hc, if_pos ⟨rfl, hc.1.trans hc.2.1.symm, hc.1.symm, hc.2.2.1.symm,
          hc.2.2.2.1.symm, rfl, hc.2.2.2.2⟩]
        rw [mul_comm]
        exact coef_sq _ (S.dA_pos b.1)
      · rw [if_neg hc, if_neg]
        · simp
        · rintro ⟨-, h2, h3, h4, h5, -, h7⟩
          exact hc ⟨h3.symm, h2.symm.trans h3.symm, h4.symm, h5.symm, h7⟩
    · intro b' _ hb'
      rw [epr_emb, if_neg (Ne.symm hb')]
      simp
    · simp
  · push Not at ha
    have hz : ∀ b, S.eprIsometry a b = 0 := fun b => epr_zero S a b (by
      push Not; exact ha b)
    simp only [hz, zero_mul, Finset.sum_const_zero]
    unfold SchurWeylData.eprProjHat
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro ⟨h1, -, -, -, -, h6, -⟩
    obtain ⟨T, hT⟩ := (supp_iff S a ⟨a.1.1, (a.1.2.1, ⟨(a.2.2.1 : ℕ), by
      rw [h1]; exact a.2.2.1.isLt⟩)⟩).1 ⟨rfl, h1.symm, rfl, rfl, h6⟩
    exact ha _ T hT

end epr

section l2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t)

private lemma coeff_orthonormal (b b' : S.TabIdx) :
    ⟪matrixCoeff μ S b, matrixCoeff μ S b'⟫_ℂ = if b = b' then 1 else 0 := by
  unfold matrixCoeff
  rw [ContinuousMap.inner_toLp]
  simp only [ContinuousMap.coe_mk]
  have h := PathRecording.lemma_3_8 μ S.dG S.irrep S.irrep_irreducible S.irrep_inequivalent
    b.1 b'.1 b.2.1 b.2.2 b'.2.1 b'.2.2
  have e : ∀ g : G, ((Real.sqrt (S.dG b'.1 : ℝ) : ℝ) : ℂ) * (S.irrep b'.1).mat g b'.2.2 b'.2.1 *
      (starRingEnd ℂ) (((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ) * (S.irrep b.1).mat g b.2.2 b.2.1) =
      (((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (S.dG b'.1 : ℝ) : ℝ) : ℂ)) *
        (star ((S.irrep b.1).mat g b.2.2 b.2.1) * (S.irrep b'.1).mat g b'.2.2 b'.2.1) := by
    intro g
    rw [map_mul, Complex.conj_ofReal]
    simp only [RCLike.star_def]
    ring
  simp_rw [e]
  rw [integral_const_mul, h]
  by_cases hb : b = b'
  · subst hb; simp
  · rw [if_neg hb, if_neg]
    intro hc
    exact hb ((tab_ext S b b').1 hc)

private lemma span_repr (f : Lp ℂ 2 μ) (hf : f ∈ matrixCoeffSpace μ S) :
    f = ∑ b, ⟪matrixCoeff μ S b, f⟫_ℂ • matrixCoeff μ S b := by
  unfold matrixCoeffSpace at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b', rfl⟩ := hx
    simp_rw [coeff_orthonormal]
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    simp_rw [inner_smul_right, mul_smul]
    rw [← Finset.smul_sum, ← hx]

private lemma trunc_sum (u : S.TabIdx → ℂ) :
    fourierTrunc μ S (∑ b, u b • matrixCoeff μ S b) = u := by
  funext b'
  unfold fourierTrunc
  rw [inner_sum]
  simp_rw [inner_smul_right, coeff_orthonormal]
  simp

end l2

section theta

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma tensorPow_eq (g : G) : tensorPow ρ t g = S.schurᴴ *
    (blockDiagonal' fun l => (S.irrep l).mat g ⊗ₖ (1 : Matrix (Fin (S.dA l)) (Fin (S.dA l)) ℂ)) *
      S.schur := by
  rw [← S.schur_intertwines g]
  calc tensorPow ρ t g = (S.schurᴴ * S.schur) * tensorPow ρ t g * (S.schurᴴ * S.schur) := by
        rw [S.schur_isometry, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The coefficient of `c_b` in `Θ_t|p⟩`. -/
private noncomputable def kap (b : S.TabIdx) (p : PathIdx N t) : ℂ :=
  ((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ)⁻¹ * ∑ T : Fin (S.dA b.1),
    star (S.schur ⟨b.1, (b.2.2, T)⟩ p.2) * S.schur ⟨b.1, (b.2.1, T)⟩ p.1

private lemma tensorPow_entry (g : G) (p : PathIdx N t) :
    tensorPow ρ t g p.2 p.1 = ∑ b : S.TabIdx,
      kap S b p * (((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ) * (S.irrep b.1).mat g b.2.2 b.2.1) := by
  rw [tensorPow_eq S g]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hB : ∀ y : Fin (S.dG l) × Fin (S.dA l),
      ∑ x, star (S.schur ⟨l, y⟩ p.2) *
        (blockDiagonal' fun l => (S.irrep l).mat g ⊗ₖ
          (1 : Matrix (Fin (S.dA l)) (Fin (S.dA l)) ℂ)) ⟨l, y⟩ x * S.schur x p.1 =
      ∑ X' : Fin (S.dG l), star (S.schur ⟨l, y⟩ p.2) * (S.irrep l).mat g y.1 X' *
        S.schur ⟨l, (X', y.2)⟩ p.1 := by
    intro y
    rw [Fintype.sum_sigma, Finset.sum_eq_single l]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun X' _ => ?_
      rw [Finset.sum_eq_single y.2]
      · simp [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro T _ hT
        simp [Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hT)]
      · simp
    · intro l' _ hl'
      apply Finset.sum_eq_zero
      intro z _
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hl')]
      simp
    · simp
  simp only [hB]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e1 : ∀ X : Fin (S.dG l), ∑ T : Fin (S.dA l), ∑ X' : Fin (S.dG l),
      star (S.schur ⟨l, (X, T)⟩ p.2) * (S.irrep l).mat g X X' * S.schur ⟨l, (X', T)⟩ p.1 =
      ∑ X' : Fin (S.dG l), ∑ T : Fin (S.dA l),
      star (S.schur ⟨l, (X, T)⟩ p.2) * (S.irrep l).mat g X X' * S.schur ⟨l, (X', T)⟩ p.1 :=
    fun X => Finset.sum_comm
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
  have hd : (0 : ℝ) < S.dG l := by exact_mod_cast X'.pos
  have hs : ((Real.sqrt (S.dG l : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (S.dG l) := Real.sqrt_pos.2 hd
    exact_mod_cast this.ne'
  unfold kap
  simp only []
  rw [mul_comm (((Real.sqrt (S.dG l : ℝ) : ℝ) : ℂ)⁻¹), mul_assoc, inv_mul_cancel_left₀ hs,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring


/-- The weights `√(d_A/d_G)` on `Tab_t`. -/
private noncomputable def Wp (b : S.TabIdx) : ℂ := ((Real.sqrt ((S.dA b.1 : ℝ) / (S.dG b.1 : ℝ)) : ℝ) : ℂ)

/-- The coordinates `W' E† D v` of `F Θ_t v` in the basis `c_b`. -/
private noncomputable def alph (v : PathIdx N t → ℂ) : S.TabIdx → ℂ :=
  diagonal (Wp S) *ᵥ (S.eprIsometryᴴ *ᵥ (S.doubleSchur *ᵥ v))

private lemma epr_sum (b : S.TabIdx) (x : S.SchurIdx × S.SchurIdx → ℂ) :
    ∑ a, star (S.eprIsometry a b) * x a =
      ∑ T : Fin (S.dA b.1), ((Real.sqrt (S.dA b.1 : ℝ) : ℝ) : ℂ)⁻¹ * x (emb S b T) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb S b)))]
  · rw [Finset.sum_image (fun x _ y _ hxy => emb_inj S b hxy)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [epr_emb, if_pos rfl, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · intro a _ ha
    have : ¬ ∃ T, a = emb S b T := by
      rintro ⟨T, rfl⟩
      exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ T))
    rw [epr_zero S a b this]
    simp

private lemma alph_eq (v : PathIdx N t → ℂ) (b : S.TabIdx) :
    ∑ p, v p * kap S b p = alph S v b := by
  unfold alph
  rw [Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [epr_sum]
  have hA : (0 : ℝ) < S.dA b.1 := by exact_mod_cast S.dA_pos b.1
  have hsA : ((Real.sqrt (S.dA b.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (S.dA b.1) := Real.sqrt_pos.2 hA
    exact_mod_cast this.ne'
  have hW : Wp S b * ((Real.sqrt (S.dA b.1 : ℝ) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ)⁻¹ := by
    unfold Wp
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _)]
    push_cast
    field_simp
  unfold kap
  simp only [SchurWeylData.doubleSchur, emb, Matrix.kroneckerMap_apply, Matrix.map_apply]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc, hW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private lemma E_Wp : S.eprIsometry * diagonal (Wp S) =
    diagonal (dg S fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) * S.eprIsometry := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : ∃ T, a = emb S b T
  · obtain ⟨T, rfl⟩ := h
    simp only [dg, emb, if_true, Wp]
    ring
  · rw [epr_zero S a b h]
    simp

end theta

section final

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t)

private lemma thetaVec_eq (p : PathIdx N t) :
    thetaVec μ ρ t p = ∑ b, kap S b p • matrixCoeff μ S b := by
  unfold thetaVec matrixCoeff
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  ext g
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact tensorPow_entry S g p

private lemma theta_eq (v : PathIdx N t → ℂ) :
    theta μ ρ t v = ∑ b, alph S v b • matrixCoeff μ S b := by
  unfold theta
  simp_rw [thetaVec_eq μ S, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← alph_eq, Finset.sum_smul]

private lemma trunc_theta (v : PathIdx N t → ℂ) :
    fourierTrunc μ S (theta μ ρ t v) = alph S v := by
  rw [theta_eq μ S, trunc_sum]

private lemma theta_mem (v : PathIdx N t → ℂ) : theta μ ρ t v ∈ matrixCoeffSpace μ S := by
  rw [theta_eq μ S]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

private lemma part3 (v : PathIdx N t → ℂ) :
    gammaF μ S (theta μ ρ t v) = (S.reweight * S.omega) *ᵥ v := by
  have key : S.doubleSchurᴴ * S.eprIsometry * diagonal (Wp S) * S.eprIsometryᴴ * S.doubleSchur =
      S.reweight * S.omega := by
    rw [reweight_eq]
    unfold SchurWeylData.omega
    rw [← epr_eprH S]
    calc S.doubleSchurᴴ * S.eprIsometry * diagonal (Wp S) * S.eprIsometryᴴ * S.doubleSchur
        = S.doubleSchurᴴ * (S.eprIsometry * diagonal (Wp S)) * S.eprIsometryᴴ * S.doubleSchur := by
          simp only [Matrix.mul_assoc]
      _ = S.doubleSchurᴴ * (diagonal (dg S fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) *
            S.eprIsometry) * S.eprIsometryᴴ * S.doubleSchur := by rw [E_Wp]
      _ = S.doubleSchurᴴ * diagonal (dg S fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) *
            (S.doubleSchur * S.doubleSchurᴴ) * (S.eprIsometry * S.eprIsometryᴴ) * S.doubleSchur := by
          rw [dS_mul_dSH]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  unfold gammaF
  rw [trunc_theta μ S]
  unfold alph SchurWeylData.Gamma
  simp only [Matrix.mulVec_mulVec]
  rw [← key]
  congr 1
  simp only [Matrix.mul_assoc]

private lemma cancel_D {n : Type} (X : Matrix (S.SchurIdx × S.SchurIdx) n ℂ) :
    S.doubleSchur * (S.doubleSchurᴴ * X) = X := by
  rw [← Matrix.mul_assoc, dS_mul_dSH, Matrix.one_mul]

private lemma cancel_E {n : Type} (X : Matrix S.TabIdx n ℂ) :
    S.eprIsometryᴴ * (S.eprIsometry * X) = X := by
  rw [← Matrix.mul_assoc, eprH_epr, Matrix.one_mul]

private lemma alph_omega (v : PathIdx N t → ℂ) : alph S (S.omega *ᵥ v) = alph S v := by
  unfold alph SchurWeylData.omega
  simp only [Matrix.mulVec_mulVec]
  rw [← epr_eprH S]
  simp only [Matrix.mul_assoc, cancel_D, cancel_E]

private lemma range_theta :
    Set.range (theta μ ρ t) = (matrixCoeffSpace μ S : Set (Lp ℂ 2 μ)) := by
  ext f
  constructor
  · rintro ⟨v, rfl⟩
    exact theta_mem μ S v
  · intro hf
    set β : S.TabIdx → ℂ := fun b => ⟪matrixCoeff μ S b, f⟫_ℂ with hβ
    set Wi : S.TabIdx → ℂ := fun b => ((Real.sqrt ((S.dG b.1 : ℝ) / (S.dA b.1 : ℝ)) : ℝ) : ℂ)
    refine ⟨S.doubleSchurᴴ *ᵥ (S.eprIsometry *ᵥ (diagonal Wi *ᵥ β)), ?_⟩
    have hal : alph S (S.doubleSchurᴴ *ᵥ (S.eprIsometry *ᵥ (diagonal Wi *ᵥ β))) = β := by
      unfold alph
      simp only [Matrix.mulVec_mulVec]
      have : diagonal (Wp S) * (S.eprIsometryᴴ * (S.doubleSchur * (S.doubleSchurᴴ *
          (S.eprIsometry * diagonal Wi)))) = diagonal (fun b => Wp S b * Wi b) := by
        calc diagonal (Wp S) * (S.eprIsometryᴴ * (S.doubleSchur * (S.doubleSchurᴴ *
              (S.eprIsometry * diagonal Wi))))
            = diagonal (Wp S) * (S.eprIsometryᴴ * ((S.doubleSchur * S.doubleSchurᴴ) *
                S.eprIsometry)) * diagonal Wi := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun b => Wp S b * Wi b) := by
              rw [dS_mul_dSH, Matrix.one_mul, eprH_epr, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      rw [this]
      have h1 : (fun b => Wp S b * Wi b) = fun _ => 1 := by
        funext b
        have hG : (0 : ℝ) < S.dG b.1 := by exact_mod_cast b.2.1.pos
        have hA : (0 : ℝ) < S.dA b.1 := by exact_mod_cast S.dA_pos b.1
        simp only [Wp, Wi]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hA.le hG.le), div_mul_div_comm,
          mul_comm (S.dA b.1 : ℝ), div_self (by positivity)]
        simp
      rw [h1]
      funext b
      simp [Matrix.mulVec_diagonal]
    rw [theta_eq μ S, hal]
    exact (span_repr μ S f hf).symm

end final

section fc

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N}

private lemma omega_idem {t : ℕ} (S : SchurWeylData ρ t) : S.omega * S.omega = S.omega := by
  unfold SchurWeylData.omega
  rw [← epr_eprH S]
  simp only [Matrix.mul_assoc, cancel_D, cancel_E]

private lemma omega_r_comm {t : ℕ} (S : SchurWeylData ρ t) :
    S.omega * S.reweight = S.reweight * S.omega := by
  rw [reweight_eq]
  unfold SchurWeylData.omega
  set f : S.ι → ℂ := fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)
  have h1 : S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur *
      (S.doubleSchurᴴ * diagonal (dg S f) * S.doubleSchur) =
      S.doubleSchurᴴ * (S.eprProjHat * diagonal (dg S f)) * S.doubleSchur := by
    simp only [Matrix.mul_assoc, cancel_D]
  have h2 : S.doubleSchurᴴ * diagonal (dg S f) * S.doubleSchur *
      (S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur) =
      S.doubleSchurᴴ * (diagonal (dg S f) * S.eprProjHat) * S.doubleSchur := by
    simp only [Matrix.mul_assoc, cancel_D]
  rw [h1, h2, epr_mul_diag, diag_mul_epr]

private lemma key_mat {t : ℕ} (S : SchurWeylData ρ t) :
    S.reweightPlus * S.omega * (S.reweight * S.omega) = S.omega := by
  calc S.reweightPlus * S.omega * (S.reweight * S.omega)
      = S.reweightPlus * (S.omega * S.reweight) * S.omega := by simp only [Matrix.mul_assoc]
    _ = S.reweightPlus * (S.reweight * S.omega) * S.omega := by rw [omega_r_comm]
    _ = (S.reweightPlus * S.reweight) * (S.omega * S.omega) := by simp only [Matrix.mul_assoc]
    _ = S.projDiag * S.omega := by rw [rP_mul_r, omega_idem]
    _ = S.omega := projDiag_omega S

private lemma theta_omega {t : ℕ} (S : SchurWeylData ρ t) (v : PathIdx N t → ℂ) :
    theta μ ρ t (S.omega *ᵥ v) = theta μ ρ t v := by
  rw [theta_eq μ S, theta_eq μ S, alph_omega]

private lemma theta_sum {t : ℕ} {ι : Type} [Fintype ι] (u : ι → PathIdx N t → ℂ) :
    theta μ ρ t (∑ i, u i) = ∑ i, theta μ ρ t (u i) := by
  unfold theta
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma theta_mulVec {t t' : ℕ} (A : Matrix (PathIdx N t') (PathIdx N t) ℂ)
    (v : PathIdx N t → ℂ) :
    theta μ ρ t' (A *ᵥ v) = ∑ p, v p • theta μ ρ t' (A *ᵥ Pi.single p 1) := by
  unfold theta
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- `Lp ∞ • ·` as an additive map. -/
private noncomputable def smulHom (e : Lp ℂ ⊤ μ) : Lp ℂ 2 μ →+ Lp ℂ 2 μ where
  toFun g := (e • g : Lp ℂ 2 μ)
  map_zero' := Lp.smul_zero _ _ _
  map_add' g₁ g₂ := Lp.add_smul e g₁ g₂

private lemma oracle_single (φ : Fin N → Lp ℂ 2 μ) (y x : Fin N) (g : Lp ℂ 2 μ) :
    oracle μ ρ (Pi.single x g) y = (entryLinf μ ρ y x • g : Lp ℂ 2 μ) := by
  unfold oracle
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'
    rw [Pi.single_eq_of_ne hx']
    exact Lp.smul_zero _ _ _
  · simp

private lemma smul_theta {t : ℕ} (y x : Fin N) (v : PathIdx N t → ℂ) :
    (entryLinf μ ρ y x • theta μ ρ t v : Lp ℂ 2 μ) =
      theta μ ρ (t + 1) (append t x y *ᵥ v) := by
  have hE : ∀ p, (entryLinf μ ρ y x • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      theta μ ρ (t + 1) (append t x y *ᵥ Pi.single p 1) := by
    intro p
    have h := congrFun (PathRecording.claim_5_6 μ ρ t x p) y
    rw [oracle_single μ (fun _ => 0) y x] at h
    exact h
  rw [theta_mulVec μ]
  unfold theta
  have : (entryLinf μ ρ y x • ∑ p, v p • thetaVec μ ρ t p : Lp ℂ 2 μ) =
      smulHom μ (entryLinf μ ρ y x) (∑ p, v p • thetaVec μ ρ t p) := rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (entryLinf μ ρ y x • (v p • thetaVec μ ρ t p) : Lp ℂ 2 μ) = _
  rw [← Lp.smul_comm, hE p]
  rfl

end fc

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, p.67 (first claim of Theorem 5.3, Eq. (5.12)): for the explicit partial
isometries `Γ_t = (Schur_t† ⊗ Schur_tᵀ) E_t` of §5.3 and every Schur–Weyl data family,
`Q^{Path}_{ρ,t+1} (I_V ⊗ Γ_t F) = (I_V ⊗ Γ_{t+1} F) Q_ρ` on inputs in `V ⊗ F⁻¹(Tab_t)`.

**Formalization Note.** A state of `V ⊗ L²(G)` is `φ : Fin N → L²(G)`; it lies in
`V ⊗ F⁻¹(Tab_t)` when every component lies in `matrixCoeffSpace μ (S t)`. `(I_V ⊗ Γ_t F) φ` is the
vector `(x, p) ↦ (Γ_t F φ_x)_p` of `V ⊗ Path_t`. -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {N : ℕ} {ρ : UnitaryRep G N} (S : (t : ℕ) → SchurWeylData ρ t) (t : ℕ)
    (φ : Fin N → Lp ℂ 2 μ) (hφ : ∀ x, φ x ∈ matrixCoeffSpace μ (S t)) :
    (fun q : Fin N × PathIdx N (t + 1) => gammaF μ (S (t + 1)) (oracle μ ρ φ q.1) q.2) =
      pathOracle (S t) (S (t + 1)) *ᵥ fun q : Fin N × PathIdx N t => gammaF μ (S t) (φ q.1) q.2 := by
  have hpre : ∀ x, ∃ w, theta μ ρ t w = φ x := fun x => by
    have h := hφ x
    rw [← SetLike.mem_coe, ← range_theta μ (S t)] at h
    exact h
  choose w hw using hpre
  obtain ⟨v, hvθ, hvΩ⟩ : ∃ v : Fin N → PathIdx N t → ℂ,
      (∀ x, theta μ ρ t (v x) = φ x) ∧ (∀ x, (S t).omega *ᵥ v x = v x) := by
    refine ⟨fun x => (S t).omega *ᵥ w x, fun x => ?_, fun x => ?_⟩
    · rw [theta_omega μ (S t), hw]
    · simp only [Matrix.mulVec_mulVec, omega_idem]
  have horc : ∀ y, oracle μ ρ φ y = theta μ ρ (t + 1) (∑ x, append t x y *ᵥ v x) := by
    intro y
    rw [theta_sum μ]
    unfold oracle
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hvθ x, smul_theta μ]
  have hu : (fun q : Fin N × PathIdx N t => gammaF μ (S t) (φ q.1) q.2) =
      fun q => (((S t).reweight * (S t).omega) *ᵥ v q.1) q.2 := by
    funext q
    rw [← hvθ q.1, part3 μ (S t)]
  rw [hu]
  funext q
  rcases q with ⟨y, q'⟩
  simp only []
  rw [horc y, part3 μ (S (t + 1))]
  have hR : (pathOracle (S t) (S (t + 1)) *ᵥ fun q : Fin N × PathIdx N t =>
      (((S t).reweight * (S t).omega) *ᵥ v q.1) q.2) (y, q') =
      ∑ x, (((S (t + 1)).reweight * (S (t + 1)).omega * append t x y * (S t).reweightPlus *
        (S t).omega) *ᵥ (((S t).reweight * (S t).omega) *ᵥ v x)) q' := by
    simp only [Matrix.mulVec, dotProduct, pathOracle, Matrix.of_apply, Fintype.sum_prod_type]
  rw [hR]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hM : (S (t + 1)).reweight * (S (t + 1)).omega * append t x y * (S t).reweightPlus *
      (S t).omega * ((S t).reweight * (S t).omega) =
      (S (t + 1)).reweight * (S (t + 1)).omega * append t x y * (S t).omega := by
    rw [Matrix.mul_assoc _ (S t).omega, Matrix.mul_assoc _ (S t).reweightPlus, ← Matrix.mul_assoc (S t).reweightPlus, key_mat]
  have hfin : (((S (t + 1)).reweight * (S (t + 1)).omega * append t x y * (S t).reweightPlus *
      (S t).omega) * ((S t).reweight * (S t).omega)) *ᵥ v x =
      ((S (t + 1)).reweight * (S (t + 1)).omega * append t x y) *ᵥ v x := by
    rw [hM, ← Matrix.mulVec_mulVec, hvΩ]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfin]
