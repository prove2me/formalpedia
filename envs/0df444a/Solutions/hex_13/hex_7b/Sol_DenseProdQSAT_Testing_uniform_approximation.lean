-- Prove2me | solution 1 for DenseProdQSAT.Testing.uniform_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:01:15.73391+00:00
-- url     : https://prove2.me/submissions/55c3861c-5cf1-494a-a8fa-f492cbbaa4b0

import Definitions.hex_5a.hex_94.Def_DenseProdQSAT_Testing_Approximation
import Definitions.hex_09.hex_7c.Def_FoundationsML_Regression_Shatters
import Theorems.hex_fa.hex_59.Thm_DenseProdQSAT_Testing_gram_rank
import Theorems.hex_4c.hex_a5.Thm_DenseProdQSAT_Testing_polynomial_kernel
import Theorems.hex_e2.hex_4e.Thm_DenseProdQSAT_Testing_zero_pattern_count
import Theorems.hex_ea.hex_29.Thm_SampleMechDesign_theorem_3_8

set_option autoImplicit false


open DenseProdQSAT.Testing

namespace UA
open scoped ComplexOrder

lemma gramSum_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (r : ℕ) : 0 ≤ GramSum M r := by
  classical
  unfold GramSum
  apply Finset.sum_nonneg
  intro I _
  exact ((Matrix.posSemidef_conjTranspose_mul_self M).submatrix _).det_nonneg

lemma gramSum_ne_zero_iff {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (r : ℕ) (h1 : 1 ≤ r)
    (h2 : r ≤ q) : GramSum M r ≠ 0 ↔ r ≤ M.rank := by
  obtain ⟨-, -, h⟩ := gram_rank M
  obtain ⟨him, hiff⟩ := h r h1 h2
  rw [← hiff]
  have hnn := Complex.nonneg_iff.mp (gramSum_nonneg M r)
  constructor
  · intro hne
    rcases hnn.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hne; apply Complex.ext
      · simp [← h]
      · simp [him]
  · intro hpos heq; rw [heq] at hpos; simp at hpos

/-- Polynomial version of the Gram sum. -/
noncomputable def gramPoly {σ : Type} {p q : ℕ} (P : Matrix (Fin p) (Fin q) (MvPolynomial σ ℂ))
    (r : ℕ) : MvPolynomial σ ℂ :=
  ∑ I ∈ (Finset.univ : Finset (Fin q)).powersetCard r,
    (((P.map (MvPolynomial.map (starRingEnd ℂ))).transpose * P).submatrix
      (fun i : I => i.val) (fun i : I => i.val)).det

lemma eval_conj_map {σ : Type} (x : σ → ℂ) (hx : ∀ a, star (x a) = x a)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.map (starRingEnd ℂ) p) = star (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) x p
  have hx' : (starRingEnd ℂ) ∘ x = x := by funext a; exact hx a
  rw [hx'] at this
  simp only [RingHomCompTriple.comp_eq] at this
  rw [← this]; rfl

lemma eval_gramPoly {σ : Type} {p q : ℕ} (P : Matrix (Fin p) (Fin q) (MvPolynomial σ ℂ))
    (r : ℕ) (x : σ → ℂ) (hx : ∀ a, star (x a) = x a) :
    MvPolynomial.eval x (gramPoly P r) = GramSum (P.map (MvPolynomial.eval x)) r := by
  unfold gramPoly GramSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, map_sum, map_mul, eval_conj_map x hx]

lemma totalDegree_det_le {σ ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (e : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ e) :
    A.det.totalDegree ≤ e * Fintype.card ι := by
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ' _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h0 : ((↑(↑(Equiv.Perm.sign σ' : ℤˣ) : ℤ) : MvPolynomial σ ℂ)).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C (σ := σ) (R := ℂ))]; exact MvPolynomial.totalDegree_C _
  rw [h0, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (A (σ' i) i).totalDegree ≤ ∑ _i : ι, e := Finset.sum_le_sum (fun i _ => hA _ _)
    _ = e * Fintype.card ι := by simp [mul_comm]

lemma totalDegree_map_conj_le {σ : Type} (p : MvPolynomial σ ℂ) :
    (MvPolynomial.map (starRingEnd ℂ) p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (RingHom.injective _)]

lemma totalDegree_gramPoly_le {σ : Type} {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) (MvPolynomial σ ℂ)) (r e : ℕ)
    (hP : ∀ a b, (P a b).totalDegree ≤ e) : (gramPoly P r).totalDegree ≤ 2 * e * r := by
  classical
  unfold gramPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  rw [Finset.mem_powersetCard] at hI
  have := totalDegree_det_le (((P.map (MvPolynomial.map (starRingEnd ℂ))).transpose * P).submatrix
      (fun i : I => i.val) (fun i : I => i.val)) (2 * e) (by
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro a _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := totalDegree_map_conj_le (P a i)
    have := hP a i; have := hP a j
    omega)
  convert this using 1
  simp [hI.2]

noncomputable def amp {n d : ℕ} (F : Finset (Fin n)) (ψ : States n d) :
    AmplitudeIndex d F → ℂ := fun a => (RealAmplitudes F ψ a : ℂ)

lemma amp_star {n d : ℕ} (F : Finset (Fin n)) (ψ : States n d) (a : AmplitudeIndex d F) :
    star (amp F ψ a) = amp F ψ a := Complex.conj_ofReal _

lemma finrank_ker_eq {m q : Type} [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix m q ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = Fintype.card q - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have : A.rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) := rfl
  omega

lemma kernel_pattern {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d) (Φ : Instance n k d)
    (F X : Finset (Fin n)) (hXF : X ⊆ Finset.univ \ F) (hX : X.Nonempty)
    (hXk : X.card ≤ k - 1) :
    ∃ G : Fin (d ^ (k - 1)) → MvPolynomial (AmplitudeIndex d F) ℂ,
      (∀ j, (G j).totalDegree ≤ 2 * k * d ^ (k - 1)) ∧
      ∀ ψ ψ' : States n d, SatisfiesOn Φ F ψ → SatisfiesOn Φ F ψ' →
        (∀ j, MvPolynomial.eval (amp F ψ) (G j) = 0 ↔
          MvPolynomial.eval (amp F ψ') (G j) = 0) →
        Module.finrank ℂ (ExtensionSpace Φ F X ψ) =
          Module.finrank ℂ (ExtensionSpace Φ F X ψ') := by
  classical
  obtain ⟨r, M, hdeg, hker⟩ := polynomial_kernel hn hk hd Φ F X hXF hX hXk
  set q := Fintype.card (Config d X) with hqdef
  let e := Fintype.equivFin (Config d X)
  let Mq : Matrix (Fin r) (Fin q) (MvPolynomial (AmplitudeIndex d F) ℂ) := M.submatrix id e.symm
  have hq : q ≤ d ^ (k - 1) := by
    rw [hqdef, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right hd hXk
  have hMdeg : ∀ a b, (Mq a b).totalDegree ≤ k := by
    intro a b
    obtain ⟨e', he', hh⟩ := hdeg a (e.symm b)
    exact (hh.totalDegree_le).trans he'
  let G : Fin (d ^ (k - 1)) → MvPolynomial (AmplitudeIndex d F) ℂ :=
    fun j => if j.val + 1 ≤ q then gramPoly Mq (j.val + 1) else 0
  -- finrank formula
  have hfr : ∀ ψ : States n d, SatisfiesOn Φ F ψ →
      Module.finrank ℂ (ExtensionSpace Φ F X ψ) =
        q - (Mq.map (MvPolynomial.eval (amp F ψ))).rank := by
    intro ψ hψ
    rw [hker ψ hψ, finrank_ker_eq]
    congr 1
    have : Mq.map (MvPolynomial.eval (amp F ψ)) =
        (M.map (MvPolynomial.eval (fun a => (RealAmplitudes F ψ a : ℂ)))).submatrix
          (Equiv.refl _) e.symm := rfl
    rw [this, Matrix.rank_submatrix]
  have hrk : ∀ ψ : States n d, ∀ r' : ℕ, 1 ≤ r' → r' ≤ q →
      (MvPolynomial.eval (amp F ψ) (gramPoly Mq r') ≠ 0 ↔
        r' ≤ (Mq.map (MvPolynomial.eval (amp F ψ))).rank) := by
    intro ψ r' h1 h2
    rw [eval_gramPoly Mq r' (amp F ψ) (amp_star F ψ)]
    exact gramSum_ne_zero_iff _ r' h1 h2
  refine ⟨G, ?_, ?_⟩
  · intro j
    simp only [G]
    split_ifs with h
    · refine (totalDegree_gramPoly_le Mq _ k hMdeg).trans ?_
      have : j.val + 1 ≤ d ^ (k - 1) := h.trans hq
      exact Nat.mul_le_mul_left _ this
    · simp
  · intro ψ ψ' hψ hψ' hpat
    rw [hfr ψ hψ, hfr ψ' hψ']
    congr 1
    -- ranks agree
    have key : ∀ ψ₁ ψ₂ : States n d,
        (∀ j, MvPolynomial.eval (amp F ψ₁) (G j) = 0 ↔
          MvPolynomial.eval (amp F ψ₂) (G j) = 0) →
        (Mq.map (MvPolynomial.eval (amp F ψ₂))).rank ≤
          (Mq.map (MvPolynomial.eval (amp F ψ₁))).rank := by
      intro ψ₁ ψ₂ hp
      by_contra hlt
      push Not at hlt
      set r' := (Mq.map (MvPolynomial.eval (amp F ψ₂))).rank with hr'
      have h1 : 1 ≤ r' := by omega
      have h2 : r' ≤ q := Matrix.rank_le_width _
      have hj : r' - 1 < d ^ (k - 1) := by omega
      have hG : G ⟨r' - 1, hj⟩ = gramPoly Mq r' := by
        simp only [G]
        have e1 : r' - 1 + 1 = r' := by omega
        have e2 : (⟨r' - 1, hj⟩ : Fin (d ^ (k - 1))).val + 1 ≤ q := by
          show r' - 1 + 1 ≤ q; omega
        rw [if_pos e2]
        show gramPoly Mq (r' - 1 + 1) = gramPoly Mq r'
        rw [e1]
      have a2 := (hrk ψ₂ r' h1 h2).mpr le_rfl
      have a1 : ¬ (MvPolynomial.eval (amp F ψ₁) (gramPoly Mq r') ≠ 0) := by
        rw [hrk ψ₁ r' h1 h2]; omega
      have := hp ⟨r' - 1, hj⟩
      rw [hG] at this
      exact a2 (this.mp (not_not.mp a1))
    exact le_antisymm (key ψ' ψ (fun j => (hpat j).symm)) (key ψ ψ' hpat)

end UA


open DenseProdQSAT.Testing

namespace UA

/-- Support of the sampling distribution (nonempty sets). -/
noncomputable def SF {n : ℕ} (k : ℕ) (F : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ \ F).powerset.filter (fun X => X.Nonempty ∧ X.card ≤ k - 1)

lemma mem_SF {n k : ℕ} (F X : Finset (Fin n)) :
    X ∈ SF k F ↔ X ⊆ Finset.univ \ F ∧ X.Nonempty ∧ X.card ≤ k - 1 := by
  classical
  unfold SF; rw [Finset.mem_filter, Finset.mem_powerset]

/-- The function `h_A` of the source. -/
noncomputable def hfun {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n)) (ψ : States n d)
    (X : Finset (Fin n)) : ℝ := by
  classical
  exact if X ∈ SF k F.toFinset then
    Real.exp d * (n : ℝ) ^ (k - 1) * ((d : ℝ) ^ X.card)⁻¹ *
      Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) else 0

def hclass {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n)) :
    Set (Finset (Fin n) → ℝ) :=
  {f | ∃ ψ, IsLocal Φ F ψ ∧ f = hfun Φ F ψ}

/-- Numerical consequence of `2^m ≤ C(a m + r, r)`. -/
lemma m_le_of_pow_le (a r m : ℕ) (ha : 1 ≤ a) (h : 2 ^ m ≤ (a * m + r).choose r) :
    (m : ℝ) ≤ (r + 1 : ℝ) + 3 * (r + 1 : ℝ) * Real.log (3 * (r + 1 : ℝ) * a) := by
  set ρ : ℝ := r + 1 with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ]; have : (0:ℝ) ≤ r := Nat.cast_nonneg r; linarith
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb : (2 : ℝ) ^ m ≤ ((a : ℝ) * m + ρ) ^ ((r : ℕ) + 1) := by
    have h1 : ((a * m + r).choose r : ℝ) ≤ ((a * m + r : ℕ) : ℝ) ^ r := by
      exact_mod_cast Nat.choose_le_pow _ _
    have h2 : (((a * m + r : ℕ) : ℝ)) ^ r ≤ ((a : ℝ) * m + ρ) ^ ((r : ℕ) + 1) := by
      have hbase : (((a * m + r : ℕ) : ℝ)) ≤ (a : ℝ) * m + ρ := by push_cast; rw [hρ]; linarith
      have hb1 : 1 ≤ (a : ℝ) * m + ρ := by nlinarith
      calc (((a * m + r : ℕ) : ℝ)) ^ r ≤ ((a : ℝ) * m + ρ) ^ r :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbase r
        _ ≤ ((a : ℝ) * m + ρ) ^ (r + 1) := pow_le_pow_right₀ hb1 (by omega)
    calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((a * m + r).choose r : ℝ) := by exact_mod_cast h
      _ ≤ _ := h1.trans h2
  have hl2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hpos : 0 < (a : ℝ) * m + ρ := by nlinarith
  -- take logs
  have hlog : (m : ℝ) * Real.log 2 ≤ ρ * Real.log ((a : ℝ) * m + ρ) := by
    have := Real.log_le_log (by positivity) hb
    rw [Real.log_pow, Real.log_pow] at this
    have e : ((r + 1 : ℕ) : ℝ) = ρ := by rw [hρ]; push_cast; ring
    rw [e] at this; exact this
  set T : ℝ := 2 * ρ * a / Real.log 2 with hT
  have hTpos : 0 < T := by rw [hT]; positivity
  have hlogT : Real.log ((a : ℝ) * m + ρ) ≤ ((a : ℝ) * m + ρ) / T + Real.log T - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hpos hTpos)
    rw [Real.log_div hpos.ne' hTpos.ne'] at this
    linarith
  have hcalc : ρ * (((a : ℝ) * m + ρ) / T) = m * Real.log 2 / 2 + ρ * Real.log 2 / (2 * a) := by
    rw [hT]; field_simp
  have hmain : (m : ℝ) * Real.log 2 / 2 ≤ ρ * Real.log 2 / (2 * a) + ρ * Real.log T := by
    have h3 : ρ * Real.log ((a : ℝ) * m + ρ) ≤ ρ * (((a : ℝ) * m + ρ) / T + Real.log T - 1) :=
      mul_le_mul_of_nonneg_left hlogT (by linarith)
    nlinarith
  have hT3 : T ≤ 3 * ρ * a := by
    rw [hT, div_le_iff₀ (by linarith)]
    have : 0 < ρ * a := by positivity
    nlinarith
  have hlog3 : 0 < Real.log (3 * ρ * a) := Real.log_pos (by nlinarith)
  have hm1 : (m : ℝ) ≤ ρ / a + (2 / Real.log 2) * (ρ * Real.log T) := by
    have : (m : ℝ) * Real.log 2 ≤ ρ * Real.log 2 / a + 2 * (ρ * Real.log T) := by
      have e : ρ * Real.log 2 / (2 * a) * 2 = ρ * Real.log 2 / a := by field_simp
      nlinarith
    have hl : 0 < Real.log 2 := by linarith
    calc (m : ℝ) = (m * Real.log 2) / Real.log 2 := by field_simp
      _ ≤ (ρ * Real.log 2 / a + 2 * (ρ * Real.log T)) / Real.log 2 :=
          div_le_div_of_nonneg_right this hl.le
      _ = ρ / a + (2 / Real.log 2) * (ρ * Real.log T) := by field_simp
  have hρa : ρ / a ≤ ρ := div_le_self (by linarith) ha'
  rcases le_or_gt (Real.log T) 0 with hLT | hLT
  · have : (2 / Real.log 2) * (ρ * Real.log T) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hLT
    nlinarith
  · have h23 : 2 / Real.log 2 ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hLT3 : Real.log T ≤ Real.log (3 * ρ * a) := Real.log_le_log hTpos hT3
    have : (2 / Real.log 2) * (ρ * Real.log T) ≤ 3 * (ρ * Real.log (3 * ρ * a)) := by
      apply mul_le_mul h23 (mul_le_mul_of_nonneg_left hLT3 (by linarith)) (by positivity)
        (by norm_num)
    nlinarith

lemma pdim_bound {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d) (Φ : Instance n k d)
    (F : List (Fin n)) (m : ℕ) (z : Fin m → Finset (Fin n))
    (hsh : FoundationsML.Regression.Shatters (hclass Φ F) z) :
    (m : ℝ) ≤ ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) +
      3 * ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) *
        Real.log (3 * ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) *
          ((d ^ (k - 1) * (2 * k * d ^ (k - 1)) : ℕ) : ℝ)) := by
  classical
  set Q := d ^ (k - 1) with hQ
  set r := Fintype.card (AmplitudeIndex d F.toFinset) with hr
  let eA := Fintype.equivFin (AmplitudeIndex d F.toFinset)
  have hKP : ∀ X, X ∈ SF k F.toFinset → ∃ G : Fin Q → MvPolynomial (AmplitudeIndex d F.toFinset) ℂ,
      (∀ j, (G j).totalDegree ≤ 2 * k * Q) ∧
      ∀ ψ ψ' : States n d, SatisfiesOn Φ F.toFinset ψ → SatisfiesOn Φ F.toFinset ψ' →
        (∀ j, MvPolynomial.eval (amp F.toFinset ψ) (G j) = 0 ↔
          MvPolynomial.eval (amp F.toFinset ψ') (G j) = 0) →
        Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) =
          Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ') := by
    intro X hX
    rw [mem_SF] at hX
    exact kernel_pattern hn hk hd Φ F.toFinset X hX.1 hX.2.1 hX.2.2
  let Gi : Fin m → Fin Q → MvPolynomial (AmplitudeIndex d F.toFinset) ℂ := fun i =>
    if h : z i ∈ SF k F.toFinset then Classical.choose (hKP (z i) h) else fun _ => 0
  let P : Fin (m * Q) → MvPolynomial (Fin r) ℂ := fun l =>
    MvPolynomial.rename eA (Gi (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)
  have hPdeg : ∀ l, (P l).totalDegree ≤ 2 * k * Q := by
    intro l
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    simp only [Gi]
    split_ifs with h
    · exact (Classical.choose_spec (hKP _ h)).1 _
    · simp
  have hzp := zero_pattern_count r (m * Q) (2 * k * Q) P hPdeg
  obtain ⟨t, ht⟩ := hsh
  choose g hg hgb using ht
  choose ψ hψ using hg
  let pat : (Fin r → ℂ) → (Fin (m * Q) → Prop) := fun x l => MvPolynomial.eval x (P l) = 0
  let y : (Fin m → Bool) → (Fin r → ℂ) := fun b => amp F.toFinset (ψ b) ∘ eA.symm
  have hevalP : ∀ b i j, MvPolynomial.eval (y b) (P (finProdFinEquiv (i, j))) =
      MvPolynomial.eval (amp F.toFinset (ψ b)) (Gi i j) := by
    intro b i j
    simp only [P, Equiv.symm_apply_apply, MvPolynomial.eval_rename, y]
    have : (amp F.toFinset (ψ b) ∘ ⇑eA.symm) ∘ ⇑eA = amp F.toFinset (ψ b) := by
      funext a; simp
    rw [this]
  have hinj : Function.Injective (fun b => pat (y b)) := by
    intro b b' hbb
    have hh : ∀ i, hfun Φ F (ψ b) (z i) = hfun Φ F (ψ b') (z i) := by
      intro i
      unfold hfun
      by_cases hz : z i ∈ SF k F.toFinset
      · simp only [if_pos hz]
        have hspec := (Classical.choose_spec (hKP (z i) hz)).2 (ψ b) (ψ b')
          (hψ b).1.2 (hψ b').1.2 (by
            intro j
            have := congrFun hbb (finProdFinEquiv (i, j))
            simp only [pat] at this
            rw [hevalP, hevalP] at this
            simp only [Gi, dif_pos hz] at this
            rw [this])
        rw [hspec]
      · simp only [if_neg hz]
    funext i
    have h1 := hgb b i
    have h2 := hgb b' i
    rw [(hψ b).2] at h1
    rw [(hψ b').2] at h2
    rw [hh i] at h1
    rw [Bool.eq_iff_iff, h1, h2]
  have hcard : 2 ^ m ≤ (Set.range pat).ncard := by
    have h1 := Set.ncard_range_of_injective hinj
    have h2 : Set.range (fun b => pat (y b)) ⊆ Set.range pat := by
      rintro _ ⟨b, rfl⟩; exact ⟨y b, rfl⟩
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [h1] at this
    simpa [Nat.card_eq_fintype_card] using this
  have hfin : 2 ^ m ≤ ((d ^ (k - 1) * (2 * k * d ^ (k - 1))) * m + r).choose r := by
    have e : m * Q * (2 * k * Q) = (d ^ (k - 1) * (2 * k * d ^ (k - 1))) * m := by
      rw [hQ]; ring
    rw [← e]; exact hcard.trans hzp
  have ha : 1 ≤ d ^ (k - 1) * (2 * k * d ^ (k - 1)) := by
    have : 1 ≤ d ^ (k - 1) := Nat.one_le_pow _ _ hd
    have : 1 ≤ 2 * k * d ^ (k - 1) := by nlinarith
    nlinarith
  exact m_le_of_pow_le _ r m ha hfin

end UA


open DenseProdQSAT.Testing MeasureTheory

namespace UA

noncomputable def pw (n d : ℕ) (X : Finset (Fin n)) : ℝ :=
  (d : ℝ) ^ X.card / (Real.exp d * (n : ℝ) ^ X.card)

lemma pw_nonneg (n d : ℕ) (X : Finset (Fin n)) : 0 ≤ pw n d X := by
  unfold pw; positivity

lemma sum_SF_le {n k d : ℕ} (hn : 1 ≤ n) (F : Finset (Fin n)) :
    ∑ X ∈ SF k F, pw n d X ≤ 1 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ X ∈ SF k F, pw n d X ≤ ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset, pw n d X :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro X _; simp)
      (fun X _ _ => pw_nonneg n d X)
  have h2 : ∑ X ∈ (Finset.univ : Finset (Fin n)).powerset, pw n d X =
      ((d : ℝ) / n + 1) ^ n / Real.exp d := by
    have := Finset.sum_pow_mul_eq_add_pow ((d : ℝ) / n) 1 (Finset.univ : Finset (Fin n))
    simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at this
    rw [← this, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro X _
    unfold pw
    rw [div_pow, div_div, mul_comm]
  have h3 : ((d : ℝ) / n + 1) ^ n ≤ Real.exp d := by
    calc ((d : ℝ) / n + 1) ^ n ≤ (Real.exp ((d : ℝ) / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((d : ℝ) / n)]) n
      _ = Real.exp d := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [h2] at h1
  calc _ ≤ _ := h1
    _ ≤ 1 := by rw [div_le_one (Real.exp_pos _)]; exact h3

noncomputable def wR {n : ℕ} (k d : ℕ) (F : Finset (Fin n)) (X : Finset (Fin n)) : ℝ := by
  classical
  exact (if X = ∅ then 1 - ∑ Y ∈ SF k F, pw n d Y else 0) + (if X ∈ SF k F then pw n d X else 0)

lemma wR_nonneg {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) (F X : Finset (Fin n)) : 0 ≤ wR k d F X := by
  unfold wR
  have := sum_SF_le (k := k) (d := d) hn F
  have := pw_nonneg n d X
  split_ifs <;> linarith

lemma sum_wR {n : ℕ} (k d : ℕ) (F : Finset (Fin n)) : ∑ X, wR k d F X = 1 := by
  classical
  unfold wR
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n)),
    ← Finset.sum_filter]
  simp only [Finset.mem_univ, if_true, Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

noncomputable def Dist {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) (F : Finset (Fin n)) : PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun X => ENNReal.ofReal (wR k d F X)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun X _ => wR_nonneg hn k d F X), sum_wR]; simp)

lemma integral_Dist {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) (F : Finset (Fin n))
    (h : Finset (Fin n) → ℝ) (h0 : h ∅ = 0) :
    ∫ X, h X ∂(Dist hn k d F).toMeasure = ∑ X ∈ SF k F, pw n d X * h X := by
  classical
  rw [integral_fintype Integrable.of_finite]
  have hs : ∀ X, (Dist hn k d F).toMeasure.real {X} = wR k d F X := by
    intro X
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton X)]
    simp only [Dist, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (wR_nonneg hn k d F X)
  simp_rw [hs, smul_eq_mul]
  unfold wR
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n)), ← Finset.sum_filter]
  simp only [Finset.mem_univ, if_true, Finset.filter_mem_eq_inter, Finset.univ_inter, h0,
    mul_zero, zero_add]

lemma empty_not_mem_SF {n : ℕ} (k : ℕ) (F : Finset (Fin n)) : (∅ : Finset (Fin n)) ∉ SF k F := by
  rw [mem_SF]; rintro ⟨_, h, _⟩; exact Finset.not_nonempty_empty h

lemma hfun_empty {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n)) (ψ : States n d) :
    hfun Φ F ψ ∅ = 0 := by
  unfold hfun; rw [if_neg (empty_not_mem_SF k _)]

lemma integral_hfun {n k d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (Φ : Instance n k d)
    (F : List (Fin n)) (ψ : States n d) :
    ∫ X, hfun Φ F ψ X ∂(Dist hn k d F.toFinset).toMeasure = Potential Φ F ψ := by
  classical
  rw [integral_Dist hn k d F.toFinset _ (hfun_empty Φ F ψ)]
  unfold Potential
  have hSF : SF k F.toFinset = (Finset.univ \ F.toFinset).powerset.filter
      (fun X => X.Nonempty ∧ X.card ≤ k - 1) := by
    ext X; rw [mem_SF, Finset.mem_filter, Finset.mem_powerset]
  rw [hSF]
  apply Finset.sum_congr rfl
  intro X hX
  have hX' : X ∈ SF k F.toFinset := by rw [hSF]; exact hX
  have hc : X.card ≤ k - 1 := ((mem_SF _ _).mp hX').2.2
  unfold hfun pw
  rw [if_pos hX']
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ X.card * (n : ℝ) ^ (k - X.card - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  have : (0 : ℝ) < (n : ℝ) ^ X.card := by positivity
  have : (0 : ℝ) < (d : ℝ) ^ X.card := by positivity
  have : (0 : ℝ) < Real.exp d := Real.exp_pos _
  field_simp

lemma hfun_mem_Icc {n k d : ℕ} (hd : 1 ≤ d) (Φ : Instance n k d) (F : List (Fin n))
    (ψ : States n d) (X : Finset (Fin n)) :
    hfun Φ F ψ X ∈ Set.Icc 0 (Real.exp d * (n : ℝ) ^ (k - 1)) := by
  unfold hfun
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hE : 0 ≤ Real.exp d * (n : ℝ) ^ (k - 1) := by positivity
  split_ifs with h
  · have hle : (Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) : ℝ) ≤ (d : ℝ) ^ X.card := by
      have : Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) ≤ d ^ X.card := by
        calc Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) ≤
              Module.finrank ℂ (QVector d X) := Submodule.finrank_le _
          _ = d ^ X.card := by
              rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_coe]
      exact_mod_cast this
    have hdp : (0 : ℝ) < (d : ℝ) ^ X.card := by positivity
    have hq : ((d : ℝ) ^ X.card)⁻¹ * (Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hdp]; linarith
    constructor
    · positivity
    · calc Real.exp d * (n : ℝ) ^ (k - 1) * ((d : ℝ) ^ X.card)⁻¹ *
            (Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) : ℝ)
          = Real.exp d * (n : ℝ) ^ (k - 1) * (((d : ℝ) ^ X.card)⁻¹ *
            (Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ) : ℝ)) := by ring
        _ ≤ Real.exp d * (n : ℝ) ^ (k - 1) * 1 := mul_le_mul_of_nonneg_left hq hE
        _ = _ := mul_one _
  · exact ⟨le_refl 0, hE⟩

lemma hclass_pm {n k d : ℕ} (Φ : Instance n k d) (F : List (Fin n)) :
    BartlettBousquetMendelson.LocalRad.IsPointwiseMeasurableClass (hclass Φ F) := by
  classical
  refine ⟨hclass Φ F, subset_rfl, ?_, fun f hf => ⟨fun _ => f, fun _ => hf, fun y => tendsto_const_nhds⟩⟩
  let g : (Finset (Fin n) → ℕ) → (Finset (Fin n) → ℝ) := fun c X =>
    if X ∈ SF k F.toFinset then Real.exp d * (n : ℝ) ^ (k - 1) * ((d : ℝ) ^ X.card)⁻¹ * c X else 0
  apply (Set.countable_range g).mono
  rintro f ⟨ψ, _, rfl⟩
  refine ⟨fun X => Module.finrank ℂ (ExtensionSpace Φ F.toFinset X ψ), ?_⟩
  funext X; simp only [g, hfun]

/-- The pseudo-dimension bound. -/
noncomputable def Pb (n k d : ℕ) (F : List (Fin n)) : ℝ :=
  ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) +
      3 * ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) *
        Real.log (3 * ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) *
          ((d ^ (k - 1) * (2 * k * d ^ (k - 1)) : ℕ) : ℝ))

lemma good_sample {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d) (Φ : Instance n k d)
    (F : List (Fin n)) (N : ℕ) (hN : 1 ≤ N) :
    ∃ S : Fin N → Finset (Fin n), ∀ ψ : States n d, IsLocal Φ F ψ →
      |(1 / (N : ℝ)) * ∑ i, hfun Φ F ψ (S i) - Potential Φ F ψ| ≤
        120 * (Real.exp d * (n : ℝ) ^ (k - 1)) * √(Pb n k d F / (N : ℝ)) +
          4 * (Real.exp d * (n : ℝ) ^ (k - 1)) * √(2 * Real.log (4 / (1 / 2)) / (N : ℝ)) := by
  classical
  have key := SampleMechDesign.theorem_3_8 (F := hclass Φ F)
    (fun f _ => Measurable.of_discrete) (hclass_pm Φ F)
    (k := Pb n k d F) (fun m z hsh => pdim_bound hn hk hd Φ F m z hsh)
    (Dist hn k d F.toFinset).toMeasure (U := Real.exp d * (n : ℝ) ^ (k - 1))
    (Filter.Eventually.of_forall (fun v f hf => by
      obtain ⟨ψ, _, rfl⟩ := hf; exact hfun_mem_Icc hd Φ F ψ v))
    hN (δ := 1 / 2) (by norm_num) (by norm_num)
  set B := {S : Fin N → Finset (Fin n) | ∃ f ∈ hclass Φ F,
      120 * (Real.exp d * (n : ℝ) ^ (k - 1)) * √(Pb n k d F / (N : ℝ)) +
        4 * (Real.exp d * (n : ℝ) ^ (k - 1)) * √(2 * Real.log (4 / (1 / 2)) / (N : ℝ)) <
      |(1 / (N : ℝ)) * ∑ i, f (S i) - ∫ v, f v ∂(Dist hn k d F.toFinset).toMeasure|} with hB
  have hne : B ≠ Set.univ := by
    intro h
    rw [h, measure_univ] at key
    have : ENNReal.ofReal (1 / 2) < 1 := by
      rw [ENNReal.ofReal_lt_one]; norm_num
    exact absurd (key.trans this) (lt_irrefl _)
  obtain ⟨S, hS⟩ := (Set.ne_univ_iff_exists_notMem B).mp hne
  refine ⟨S, fun ψ hψ => ?_⟩
  rw [hB, Set.mem_ofPred_eq, not_exists] at hS
  have := hS (hfun Φ F ψ)
  rw [← integral_hfun hn hd Φ F ψ]
  push Not at this
  exact this ⟨ψ, hψ, rfl⟩

/-- The approximating collection obtained from a sample. -/
noncomputable def collOf {n k L : ℕ} (F : List (Fin n)) (S : Fin L → Finset (Fin n)) :
    ApproximatingCollection n k L F.toFinset := by
  classical
  exact { sets := fun ℓ => if S ℓ ∈ SF k F.toFinset then S ℓ else ∅
          outside := fun ℓ => by
            split_ifs with h
            · exact ((mem_SF _ _).mp h).1
            · exact Finset.empty_subset _
          small := fun ℓ => by
            split_ifs with h
            · exact ((mem_SF _ _).mp h).2.2
            · simp }

lemma approx_eq {n k d L : ℕ} (Φ : Instance n k d) (F : List (Fin n)) (ψ : States n d)
    (S : Fin L → Finset (Fin n)) :
    ApproxPotential Φ F ψ (collOf (k := k) F S) = (1 / (L : ℝ)) * ∑ i, hfun Φ F ψ (S i) := by
  classical
  unfold ApproxPotential
  rw [div_mul_eq_mul_div, mul_comm (1 / (L : ℝ)), mul_one_div, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ℓ _
  by_cases h : S ℓ ∈ SF k F.toFinset
  · have hs : (collOf (k := k) F S).sets ℓ = S ℓ := by
      show (if S ℓ ∈ SF k F.toFinset then S ℓ else ∅) = S ℓ
      exact if_pos h
    simp only [hs, hfun, if_pos h, if_pos ((mem_SF _ _).mp h).2.1]; rw [hs]; ring
  · have hs : (collOf (k := k) F S).sets ℓ = ∅ := by
      show (if S ℓ ∈ SF k F.toFinset then S ℓ else ∅) = ∅
      exact if_neg h
    simp only [hs, hfun, if_neg h, Finset.not_nonempty_empty, if_false]; ring

end UA


open DenseProdQSAT.Testing

namespace UA

lemma tau_J_gt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ε / 32 < Tau (ScaleCount ε) := by
  unfold Tau ScaleCount
  set x := Real.log (16 / ε) / Real.log 2 with hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : 1 < 16 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hxpos : 0 ≤ x := div_nonneg (Real.log_pos h16).le hl2.le
  have hJ : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos
  have h2J : (2:ℝ) ^ ⌈x⌉₊ < 32 / ε := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have : Real.log 2 * (⌈x⌉₊ : ℝ) < Real.log 2 * (x + 1) := mul_lt_mul_of_pos_left hJ hl2
    calc Real.exp (Real.log 2 * (⌈x⌉₊ : ℝ)) < Real.exp (Real.log 2 * (x + 1)) :=
          Real.exp_lt_exp.mpr this
      _ = 32 / ε := by
        rw [mul_add, hx, mul_div_cancel₀ _ hl2.ne', mul_one, Real.exp_add,
          Real.exp_log (by positivity), Real.exp_log (by norm_num)]
        ring
  rw [inv_pow]
  have hpos : (0:ℝ) < 2 ^ ⌈x⌉₊ := by positivity
  rw [lt_inv_comm₀ (by positivity) hpos, inv_div]
  exact h2J

/-- The constant `c₁` (depends only on `k, d`). -/
noncomputable def cA (k d : ℕ) : ℝ := ((d ^ (k - 1) * (2 * k * d ^ (k - 1)) : ℕ) : ℝ)
noncomputable def cR (d : ℕ) : ℝ := 259 * d * Real.exp d
noncomputable def c1 (k d : ℕ) : ℝ := (1 + 3 * Real.log (3 * cA k d * cR d)) / Real.log 2 + 3

lemma cA_ge (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) : 1 ≤ cA k d := by
  unfold cA
  have : 1 ≤ d ^ (k - 1) * (2 * k * d ^ (k - 1)) := by
    have h1 : 1 ≤ d ^ (k - 1) := Nat.one_le_pow _ _ hd
    have h2 : 1 ≤ 2 * k * d ^ (k - 1) := by
      have : 1 ≤ 2 * k := by omega
      nlinarith
    nlinarith
  exact_mod_cast this

lemma cR_ge (d : ℕ) (hd : 1 ≤ d) : 1 ≤ cR d := by
  unfold cR
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : 1 ≤ Real.exp d := Real.one_le_exp (by positivity)
  nlinarith

lemma c0_nonneg (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) : 0 ≤ 1 + 3 * Real.log (3 * cA k d * cR d) := by
  have := cA_ge k d hk hd
  have := cR_ge d hd
  have : 0 ≤ Real.log (3 * cA k d * cR d) := Real.log_nonneg (by nlinarith)
  linarith

lemma c1_nonneg (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) : 0 ≤ c1 k d := by
  unfold c1
  have := c0_nonneg k d hk hd
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma pb_bound {n k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (F : List (Fin n)) (hF : (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε) + 1) :
    Pb n k d F ≤ cR d / ε * (c1 k d * Real.log (2 / ε)) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : 1 ≤ Real.exp d := Real.one_le_exp (by positivity)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set u := Real.exp d / ε with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hε]; linarith
  have hτ := tau_J_gt hε hε1
  have hFu : (F.length : ℝ) ≤ 128 * u + 1 := by
    have : 4 * Real.exp d / Tau (ScaleCount ε) ≤ 128 * u := by
      rw [div_le_iff₀ (by linarith), hu]
      have : 4 * Real.exp d = 128 * (Real.exp d / ε) * (ε / 32) := by field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hτ.le (by positivity)
    linarith
  have hcard : (Fintype.card (AmplitudeIndex d F.toFinset) : ℝ) ≤ 2 * d * F.length := by
    have : Fintype.card (AmplitudeIndex d F.toFinset) = F.toFinset.card * (d * 2) := by
      simp only [AmplitudeIndex, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool]
    rw [this]
    have h := List.toFinset_card_le F
    have : ((F.toFinset.card : ℕ) : ℝ) ≤ F.length := by exact_mod_cast h
    push_cast
    nlinarith
  set ρ : ℝ := ((Fintype.card (AmplitudeIndex d F.toFinset) : ℕ) + 1 : ℝ) with hρ
  have hρ1 : 1 ≤ ρ := by rw [hρ]; have := Nat.cast_nonneg (α := ℝ) (Fintype.card (AmplitudeIndex d F.toFinset)); linarith
  have hρR : ρ ≤ cR d / ε := by
    have e : cR d / ε = 259 * d * u := by rw [cR, hu]; ring
    rw [e, hρ]
    have : (2 : ℝ) * d * F.length ≤ 2 * d * (128 * u + 1) := by
      apply mul_le_mul_of_nonneg_left hFu; positivity
    nlinarith
  have hA := cA_ge k d hk hd
  have hR := cR_ge d hd
  unfold Pb
  rw [← hρ]
  change ρ + 3 * ρ * Real.log (3 * ρ * cA k d) ≤ _
  have hlog1 : Real.log (3 * ρ * cA k d) ≤ Real.log (3 * cA k d * cR d) + Real.log (2 / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have : 3 * ρ * cA k d ≤ 3 * cA k d * (cR d / ε) := by nlinarith
    calc 3 * ρ * cA k d ≤ 3 * cA k d * (cR d / ε) := this
      _ ≤ 3 * cA k d * cR d * (2 / ε) := by
          rw [mul_div_assoc', mul_div_assoc']
          apply div_le_div_of_nonneg_right _ hε.le
          nlinarith
  have hlogpos : 0 ≤ Real.log (3 * ρ * cA k d) := Real.log_nonneg (by nlinarith)
  set c₀ := 1 + 3 * Real.log (3 * cA k d * cR d) with hc₀
  have hc0 : 0 ≤ c₀ := c0_nonneg k d hk hd
  have hℓ : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hstep1 : ρ + 3 * ρ * Real.log (3 * ρ * cA k d) ≤ cR d / ε * (c₀ + 3 * Real.log (2 / ε)) := by
    have h1 : 1 + 3 * Real.log (3 * ρ * cA k d) ≤ c₀ + 3 * Real.log (2 / ε) := by rw [hc₀]; linarith
    calc ρ + 3 * ρ * Real.log (3 * ρ * cA k d) = ρ * (1 + 3 * Real.log (3 * ρ * cA k d)) := by ring
      _ ≤ cR d / ε * (1 + 3 * Real.log (3 * ρ * cA k d)) :=
          mul_le_mul_of_nonneg_right hρR (by linarith)
      _ ≤ cR d / ε * (c₀ + 3 * Real.log (2 / ε)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold c1
  rw [← hc₀, add_mul, div_mul_eq_mul_div]
  have : c₀ ≤ c₀ * Real.log (2 / ε) / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hℓ hc0
  linarith

lemma sqrt_div_le {x N c : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (h : x ≤ c ^ 2 * N) : √(x / N) ≤ c := by
  rw [show c = √(c ^ 2) from (Real.sqrt_sq hc).symm]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ hN]; exact h

end UA

theorem solution (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      1 ≤ ApproxSize K ε ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (Φ : Instance n k d)
      (F : List (Fin n)), F.Nodup →
      (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε) + 1 →
      ∃ Q : ApproximatingCollection n k (ApproxSize K ε) F.toFinset,
        ∀ ψ : States n d, IsLocal Φ F ψ →
          |ApproxPotential Φ F ψ Q - Potential Φ F ψ| ≤
            ε / 256 * (n : ℝ) ^ (k - 1) := by
  classical
  set E := Real.exp d with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hR := UA.cR_ge d hd
  have hc1 := UA.c1_nonneg k d hk hd
  set K₁ : ℝ := 61440 ^ 2 * E ^ 2 * UA.cR d * UA.c1 k d with hK₁
  set K₂ : ℝ := 6 * 2048 ^ 2 * E ^ 2 with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₁ + K₂, by linarith, fun ε hε hε1 => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hℓ0 : 0 < Real.log (2 / ε) := lt_of_lt_of_le hl2 hℓ
  have hNge : (K₁ + K₂) * ε⁻¹ ^ 3 * Real.log (2 / ε) ≤ (ApproxSize (K₁ + K₂) ε : ℝ) :=
    Nat.le_ceil _
  have hpos : 0 < (K₁ + K₂) * ε⁻¹ ^ 3 * Real.log (2 / ε) := by positivity
  have hNpos : (0 : ℝ) < ApproxSize (K₁ + K₂) ε := lt_of_lt_of_le hpos hNge
  have hN1 : 1 ≤ ApproxSize (K₁ + K₂) ε := by
    have : 0 < ApproxSize (K₁ + K₂) ε := by exact_mod_cast hNpos
    omega
  refine ⟨hN1, fun n hn Φ F _ hF => ?_⟩
  set N := ApproxSize (K₁ + K₂) ε with hNdef
  obtain ⟨S, hS⟩ := UA.good_sample hn hk hd Φ F N hN1
  refine ⟨UA.collOf F S, fun ψ hψ => ?_⟩
  rw [UA.approx_eq]
  refine (hS ψ hψ).trans ?_
  have hPb := UA.pb_bound hk hd ε hε hε1 F hF
  have hεi : 1 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε]; simpa using hε1
  have hn' : 0 ≤ (n : ℝ) ^ (k - 1) := by positivity
  -- first square root
  have hs1 : √(UA.Pb n k d F / (N : ℝ)) ≤ ε / (61440 * E) := by
    apply UA.sqrt_div_le hNpos (by positivity)
    refine hPb.trans ?_
    have h1 : K₁ * ε⁻¹ ^ 3 * Real.log (2 / ε) ≤ (N : ℝ) := by
      refine le_trans ?_ hNge
      have : 0 ≤ K₂ * ε⁻¹ ^ 3 * Real.log (2 / ε) := by positivity
      nlinarith
    have e : (ε / (61440 * E)) ^ 2 * (K₁ * ε⁻¹ ^ 3 * Real.log (2 / ε)) =
        UA.cR d / ε * (UA.c1 k d * Real.log (2 / ε)) := by
      rw [hK₁]; field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hs2 : √(2 * Real.log (4 / (1 / 2)) / (N : ℝ)) ≤ ε / (2048 * E) := by
    apply UA.sqrt_div_le hNpos (by positivity)
    have h1 : K₂ * ε⁻¹ ^ 3 * Real.log (2 / ε) ≤ (N : ℝ) := by
      refine le_trans ?_ hNge
      have : 0 ≤ K₁ * ε⁻¹ ^ 3 * Real.log (2 / ε) := by positivity
      nlinarith
    have e : (ε / (2048 * E)) ^ 2 * (K₂ * ε⁻¹ ^ 3 * Real.log (2 / ε)) =
        6 * ε⁻¹ * Real.log (2 / ε) := by
      rw [hK₂]; field_simp
    have h8 : 2 * Real.log (4 / (1 / 2)) = 6 * Real.log 2 := by
      rw [show (4 : ℝ) / (1 / 2) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [h8]
    calc 6 * Real.log 2 ≤ 6 * ε⁻¹ * Real.log (2 / ε) := by nlinarith
      _ = (ε / (2048 * E)) ^ 2 * (K₂ * ε⁻¹ ^ 3 * Real.log (2 / ε)) := e.symm
      _ ≤ (ε / (2048 * E)) ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hU : 0 ≤ E * (n : ℝ) ^ (k - 1) := by positivity
  calc 120 * (E * (n : ℝ) ^ (k - 1)) * √(UA.Pb n k d F / (N : ℝ)) +
        4 * (E * (n : ℝ) ^ (k - 1)) * √(2 * Real.log (4 / (1 / 2)) / (N : ℝ))
      ≤ 120 * (E * (n : ℝ) ^ (k - 1)) * (ε / (61440 * E)) +
        4 * (E * (n : ℝ) ^ (k - 1)) * (ε / (2048 * E)) := by
        gcongr
    _ = ε / 256 * (n : ℝ) ^ (k - 1) := by field_simp; ring

