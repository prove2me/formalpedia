-- Prove2me | solution 1 for LeftoverQKD.proposition_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:25:03.244252+00:00
-- url     : https://prove2.me/submissions/31c1877f-65eb-4d8e-a27e-5ca87ab411bc

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_25.hex_19.Def_LeftoverQKD_Sampling
import Definitions.hex_bc.hex_0e.Def_LeftoverQKD_Protocol
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

open Matrix
open scoped ENNReal MatrixOrder ComplexOrder Kronecker

set_option autoImplicit false

namespace LQ10

/-- Hamming distance. -/
def dist {n : ℕ} (x y : Fin n → Bool) : ℕ := (Finset.univ.filter fun j => x j ≠ y j).card

/-- `α^{nα} (1−α)^{n(1−α)} = 2^{−n h(α)}`. -/
lemma pow_entropy (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.rpow α (n * α) * Real.rpow (1 - α) (n * (1 - α)) =
      Real.rpow 2 (-(n * WildeQIT.binaryEntropy α)) := by
  have e1 : Real.rpow α (n * α) = Real.rpow 2 (n * α * Real.logb 2 α) := by
    rw [show (Real.rpow 2 (n * α * Real.logb 2 α)) = (2 : ℝ) ^ (Real.logb 2 α * (n * α)) by
      rw [mul_comm]; rfl]
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h0]; rfl
  have e2 : Real.rpow (1 - α) (n * (1 - α)) = Real.rpow 2 (n * (1 - α) * Real.logb 2 (1 - α)) := by
    rw [show (Real.rpow 2 (n * (1 - α) * Real.logb 2 (1 - α))) =
      (2 : ℝ) ^ (Real.logb 2 (1 - α) * (n * (1 - α))) by rw [mul_comm]; rfl]
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]; rfl
  rw [e1, e2]
  show (2 : ℝ) ^ (n * α * Real.logb 2 α) * (2 : ℝ) ^ (n * (1 - α) * Real.logb 2 (1 - α)) =
    (2 : ℝ) ^ (-(n * WildeQIT.binaryEntropy α))
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  unfold WildeQIT.binaryEntropy
  ring

/-- Hamming balls: `#{x : d(x, y) < nα} ≤ 2^{n h(α)}` for `0 < α < 1/2`. -/
lemma ball_card {n : ℕ} (y : Fin n → Bool) {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    ((Finset.univ.filter fun x : Fin n → Bool => (dist x y : ℝ) < n * α).card : ℝ) ≤
      Real.rpow 2 (n * WildeQIT.binaryEntropy α) := by
  set w : (Fin n → Bool) → ℝ := fun x => ∏ j, (if x j ≠ y j then α else 1 - α) with hw
  have hsum : ∑ x, w x = 1 := by
    rw [hw]
    rw [← Fintype.prod_sum (fun j (b : Bool) => if b ≠ y j then α else 1 - α)]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [Fintype.sum_bool]
    cases y j <;> simp
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    Finset.prod_nonneg (fun j _ => by split_ifs <;> linarith)
  have hwx : ∀ x, w x = α ^ (dist x y) * (1 - α) ^ (n - dist x y) := by
    intro x
    show ∏ j, (if x j ≠ y j then α else 1 - α) = _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    unfold dist
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin n => x j ≠ y j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  set c := Real.rpow 2 (-(n * WildeQIT.binaryEntropy α)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hlow : ∀ x, (dist x y : ℝ) < n * α → c ≤ w x := by
    intro x hx
    rw [hwx, hc, ← pow_entropy n h0 (by linarith)]
    set dd := dist x y
    have hdn : dd ≤ n := by
      unfold dd dist
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hr : (1 - α) ^ (n - dd) * α ^ dd = (1 - α) ^ (n : ℝ) * (α / (1 - α)) ^ (dd : ℝ) := by
      rw [Real.div_rpow h0.le (by linarith), ← Real.rpow_natCast, ← Real.rpow_natCast,
        Nat.cast_sub hdn, Real.rpow_sub (by linarith)]
      field_simp
    have hr2 : Real.rpow α (n * α) * Real.rpow (1 - α) (n * (1 - α)) =
        (1 - α) ^ (n : ℝ) * (α / (1 - α)) ^ (n * α) := by
      show α ^ (n * α) * (1 - α) ^ (n * (1 - α)) = (1 - α) ^ (n : ℝ) * (α / (1 - α)) ^ (n * α)
      rw [Real.div_rpow h0.le (by linarith), mul_sub, mul_one, Real.rpow_sub (by linarith)]
      field_simp
    have h1a : 0 < 1 - α := by linarith
    rw [mul_comm (α ^ dd), hr, hr2]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h1a.le _)
    apply Real.rpow_le_rpow_of_exponent_ge (div_pos h0 h1a)
    · rw [div_le_one (by linarith)]; linarith
    · exact hx.le
  have hcount : ((Finset.univ.filter fun x : Fin n → Bool => (dist x y : ℝ) < n * α).card : ℝ) * c
      ≤ 1 := by
    rw [← hsum]
    calc ((Finset.univ.filter fun x : Fin n → Bool => (dist x y : ℝ) < n * α).card : ℝ) * c
        = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (dist x y : ℝ) < n * α), c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (dist x y : ℝ) < n * α), w x :=
          Finset.sum_le_sum (fun x hx => hlow x (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x, w x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => hw0 x)
  have hcc : c * Real.rpow 2 (n * WildeQIT.binaryEntropy α) = 1 := by
    rw [hc]
    show (2 : ℝ) ^ (-(n * WildeQIT.binaryEntropy α)) * (2 : ℝ) ^ (n * WildeQIT.binaryEntropy α) = 1
    rw [← Real.rpow_add (by norm_num)]; simp
  have hM0 : 0 < Real.rpow 2 (n * WildeQIT.binaryEntropy α) := Real.rpow_pos_of_pos (by norm_num) _
  calc ((Finset.univ.filter fun x : Fin n → Bool => (dist x y : ℝ) < n * α).card : ℝ)
      = ((Finset.univ.filter fun x : Fin n → Bool => (dist x y : ℝ) < n * α).card : ℝ) * c *
          Real.rpow 2 (n * WildeQIT.binaryEntropy α) := by rw [mul_assoc, hcc, mul_one]
    _ ≤ 1 * Real.rpow 2 (n * WildeQIT.binaryEntropy α) := by gcongr
    _ = _ := one_mul _


open LeftoverQKD

lemma card_filter_orderEmb {m n : ℕ} (t : Finset (Fin m)) (h : t.card = n) (Pp : Fin m → Prop)
    [DecidablePred Pp] :
    (Finset.univ.filter (fun j : Fin n => Pp (t.orderEmbOfFin h j))).card = (t.filter Pp).card := by
  calc (Finset.univ.filter (fun j : Fin n => Pp (t.orderEmbOfFin h j))).card
      = ((Finset.univ.filter (fun j : Fin n => Pp (t.orderEmbOfFin h j))).map
          (t.orderEmbOfFin h).toEmbedding).card := (Finset.card_map _).symm
    _ = ((Finset.univ.map (t.orderEmbOfFin h).toEmbedding).filter Pp).card := by
        rw [Finset.filter_map]; rfl
    _ = (t.filter Pp).card := by rw [Finset.map_orderEmbOfFin_univ]

lemma dist_keyPart {k n : ℕ} (a b : Fin (k + n) → Bool) (s : KSub k n) :
    dist (keyPart a s) (keyPart b s) = errCount (fun i => a i != b i) s.1ᶜ := by
  unfold dist errCount keyPart
  rw [card_filter_orderEmb (s.1ᶜ) _ (fun i => a i ≠ b i)]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp

/-- `Pr[pe ∧ Ω] ≤ ε_pe(ν)`, from the definition of `ε_pe` as a worst case over error patterns
(the content of Proposition 9 / (B5)). -/
lemma pe_omega_le (k n : ℕ) (Qtol ν : ℝ)
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool))) :
    (samplingLaw P).toOuterMeasure {w | peEvent Qtol w ∧
      Qtol + ν ≤ (dist (keyPart w.1.1 w.2) (keyPart w.1.2 w.2) : ℝ) / n} ≤ epsPe k n Qtol ν := by
  unfold samplingLaw
  rw [PMF.toOuterMeasure_bind_apply]
  have hz : ∀ ab : (Fin (k + n) → Bool) × (Fin (k + n) → Bool),
      ((uniformSubset k n).map fun s => (ab, s)).toOuterMeasure {w | peEvent Qtol w ∧
        Qtol + ν ≤ (dist (keyPart w.1.1 w.2) (keyPart w.1.2 w.2) : ℝ) / n} =
        failProb k n Qtol ν (fun i => ab.1 i != ab.2 i) := by
    intro ab
    rw [PMF.toOuterMeasure_map_apply]
    unfold failProb
    congr 1
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq, failEvent, peEvent, dist_keyPart]
  simp_rw [hz]
  calc ∑' ab, P ab * failProb k n Qtol ν (fun i => ab.1 i != ab.2 i)
      ≤ ∑' ab, P ab * epsPe k n Qtol ν := by
        refine ENNReal.tsum_le_tsum (fun ab => ?_)
        gcongr
        exact le_iSup (fun z => failProb k n Qtol ν z) _
    _ = epsPe k n Qtol ν := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Splitting an event according to the key strings. -/
lemma sum_key {k n : ℕ} (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool)))
    (A : (((Fin (k + n) → Bool) × (Fin (k + n) → Bool)) × KSub k n) → Prop)
    (S : (Fin n → Bool) × (Fin n → Bool) → Prop) [DecidablePred S] :
    ∑ xy ∈ Finset.univ.filter S, (samplingLaw P).toOuterMeasure
        {w | A w ∧ keyPart w.1.1 w.2 = xy.1 ∧ keyPart w.1.2 w.2 = xy.2} =
      (samplingLaw P).toOuterMeasure {w | A w ∧ S (keyPart w.1.1 w.2, keyPart w.1.2 w.2)} := by
  classical
  simp only [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hS : A w ∧ S (keyPart w.1.1 w.2, keyPart w.1.2 w.2)
  · rw [Set.indicator_of_mem (by exact hS)]
    rw [Finset.sum_eq_single (keyPart w.1.1 w.2, keyPart w.1.2 w.2)]
    · rw [Set.indicator_of_mem (by exact ⟨hS.1, rfl, rfl⟩)]
    · intro xy _ hxy
      rw [Set.indicator_of_notMem]
      rintro ⟨-, h1, h2⟩
      exact hxy (Prod.ext h1.symm h2.symm)
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩) h
  · rw [Set.indicator_of_notMem (by exact hS)]
    refine Finset.sum_eq_zero (fun xy hxy => ?_)
    rw [Set.indicator_of_notMem]
    rintro ⟨h1, h2, h3⟩
    apply hS
    refine ⟨h1, ?_⟩
    have : (keyPart w.1.1 w.2, keyPart w.1.2 w.2) = xy := Prod.ext h2 h3
    rw [this]
    exact (Finset.mem_filter.mp hxy).2


section Mat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sqrt_diag (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    CFC.sqrt (diagonal (fun i => ((r i : ℝ) : ℂ))) = diagonal (fun i => ((Real.sqrt (r i) : ℝ) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr i)]
  · apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    exact_mod_cast Real.sqrt_nonneg (r i)

lemma traceNorm_psd {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) : WildeQIT.traceNorm Q = Q.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hQ.1.eq, CFC.sqrt_mul_self Q hQ.nonneg]

lemma traceNorm_diag (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    WildeQIT.traceNorm (diagonal (fun i => ((r i : ℝ) : ℂ))) = ∑ i, r i := by
  rw [traceNorm_psd]
  · simp [trace_diagonal]
  · apply Matrix.PosSemidef.diagonal
    intro i; simp only [Pi.zero_apply]; exact_mod_cast hr i

end Mat

section Kron

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma kron_one_apply (T : Matrix B B ℂ) (p q : A × B) :
    ((1 : Matrix A A ℂ) ⊗ₖ T) p q = if p.1 = q.1 then T p.2 q.2 else 0 := by
  rw [kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma kron_one_psd {T : Matrix B B ℂ} (hT : T.PosSemidef) :
    ((1 : Matrix A A ℂ) ⊗ₖ T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
  · rw [Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_one, hT.1.eq]
  · have : star v ⬝ᵥ (((1 : Matrix A A ℂ) ⊗ₖ T) *ᵥ v) =
        ∑ x, star (fun e => v (x, e)) ⬝ᵥ (T *ᵥ fun e => v (x, e)) := by
      simp only [dotProduct, mulVec, kron_one_apply, Fintype.sum_prod_type, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'; simp [Ne.symm hx']
      · simp
    rw [this]
    exact Finset.sum_nonneg (fun x _ => hT.dotProduct_mulVec_nonneg _)

lemma sqrt_kron_one {σ : Matrix B B ℂ} (hσ : σ.PosSemidef) :
    CFC.sqrt ((1 : Matrix A A ℂ) ⊗ₖ σ) = (1 : Matrix A A ℂ) ⊗ₖ CFC.sqrt σ := by
  apply CFC.sqrt_unique
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
  · exact (kron_one_psd (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ))).nonneg

/-- The trace-norm estimate behind (B6): for a diagonal `q ≥ 0` on `A × B` with at most `M`
nonzero entries in each column `y`, `‖√q (1 ⊗ T)‖₁² ≤ (Σ q) · M · Tr(T T†)`. -/
lemma tn_bound (q : A × B → ℝ) (hq : ∀ i, 0 ≤ q i) (T : Matrix B B ℂ) (M : ℝ)
    (hM : ∀ y, ((Finset.univ.filter fun x => q (x, y) ≠ 0).card : ℝ) ≤ M) :
    WildeQIT.traceNorm (diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)) *
        ((1 : Matrix A A ℂ) ⊗ₖ T)) ^ 2 ≤
      (∑ i, q i) * (M * ∑ y, ∑ y', ‖T y y'‖ ^ 2) := by
  set X := diagonal (fun i => ((Real.sqrt (q i) : ℝ) : ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ T) with hX
  obtain ⟨U, hU, hf⟩ := (BenyOreshkov.AQEC.traceNorm_dual X).1.1
  have hUU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  set w : A × B → ℂ := fun i => ∑ y', T i.2 y' * U (i.1, y') i with hw
  have hXii : ∀ i, (X * U) i i = ((Real.sqrt (q i) : ℝ) : ℂ) * w i := by
    intro i
    rw [hX, Matrix.mul_assoc, diagonal_mul]
    congr 1
    rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i.1]
    · simp [kron_one_apply, hw]
    · intro x' _ hx'
      refine Finset.sum_eq_zero (fun y' _ => ?_)
      simp [kron_one_apply, Ne.symm hx']
    · simp
  have htr : (X * U).trace = ∑ i, ((Real.sqrt (q i) : ℝ) : ℂ) * w i := by
    simp only [trace, diag, hXii]
  -- `‖w i‖² ≤ Σ_{y'} ‖T_{y y'}‖²`
  have hwb : ∀ i : A × B, ‖w i‖ ^ 2 ≤ ∑ y', ‖T i.2 y'‖ ^ 2 := by
    intro i
    have h1 : ‖w i‖ ≤ ∑ y', ‖T i.2 y'‖ * ‖U (i.1, y') i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y' _ => norm_mul_le _ _))
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y' => ‖T i.2 y'‖)
      (fun y' => ‖U (i.1, y') i‖)
    have h3 : ∑ y', ‖U (i.1, y') i‖ ^ 2 ≤ 1 := by
      have hcol : ∑ r : A × B, ‖U r i‖ ^ 2 = 1 := by
        have := congrFun (congrFun hUU i) i
        rw [mul_apply, Matrix.one_apply_eq] at this
        have h4 := congrArg Complex.re this
        simp only [conjTranspose_apply, Complex.re_sum, Complex.one_re] at h4
        rw [← h4]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.mul_re]
      rw [← hcol]
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.image (fun y' : B => ((i.1, y') : A × B))) (t := Finset.univ)
        (f := fun r => ‖U r i‖ ^ 2) (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      rwa [Finset.sum_image (fun a _ b _ h => by simpa using h)] at this
    have h5 : Real.sqrt (∑ y', ‖U (i.1, y') i‖ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact h3
    have h6 : ‖w i‖ ≤ Real.sqrt (∑ y', ‖T i.2 y'‖ ^ 2) := by
      calc ‖w i‖ ≤ Real.sqrt (∑ y', ‖T i.2 y'‖ ^ 2) * Real.sqrt (∑ y', ‖U (i.1, y') i‖ ^ 2) :=
            h1.trans h2
        _ ≤ Real.sqrt (∑ y', ‖T i.2 y'‖ ^ 2) * 1 := by gcongr
        _ = _ := mul_one _
    calc ‖w i‖ ^ 2 ≤ Real.sqrt (∑ y', ‖T i.2 y'‖ ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  -- Cauchy–Schwarz over the support of `q`
  set g : A × B → ℝ := fun i => if q i = 0 then 0 else ‖w i‖ with hg
  have hnorm : WildeQIT.traceNorm X ≤ ∑ i, Real.sqrt (q i) * g i := by
    rw [hf, htr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hg]
    by_cases h : q i = 0
    · simp [h]
    · simp [h]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (q i)) g
  have hq2 : ∑ i, Real.sqrt (q i) ^ 2 = ∑ i, q i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hq i))
  have hg2 : ∑ i, g i ^ 2 ≤ M * ∑ y, ∑ y', ‖T y y'‖ ^ 2 := by
    have hstep : ∀ i : A × B, g i ^ 2 ≤ (if q i = 0 then 0 else ∑ y', ‖T i.2 y'‖ ^ 2) := by
      intro i
      rw [hg]
      by_cases h : q i = 0
      · simp [h]
      · simp only [h, if_false]; exact hwb i
    refine (Finset.sum_le_sum (fun i _ => hstep i)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    have : ∑ x, (if q (x, y) = 0 then 0 else ∑ y', ‖T y y'‖ ^ 2) =
        ((Finset.univ.filter fun x => q (x, y) ≠ 0).card : ℝ) * ∑ y', ‖T y y'‖ ^ 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hM y) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have htn0 : 0 ≤ WildeQIT.traceNorm X := by rw [hf]; exact norm_nonneg _
  rw [hq2] at hcs
  calc WildeQIT.traceNorm X ^ 2 ≤ (Real.sqrt (∑ i, q i) * Real.sqrt (∑ i, g i ^ 2)) ^ 2 := by
        gcongr; exact hnorm.trans hcs
    _ = (∑ i, q i) * (∑ i, g i ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hq i)),
          Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    _ ≤ (∑ i, q i) * (M * ∑ y, ∑ y', ‖T y y'‖ ^ 2) := by
        gcongr
        exact Finset.sum_nonneg (fun i _ => hq i)

end Kron

lemma meas_le_one {α : Type} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a, S.indicator p a ≤ ∑' a, p a :=
        ENNReal.tsum_le_tsum (fun a => Set.indicator_le_self S p a)
    _ = 1 := p.tsum_coe

lemma log2E_le {t L : ℝ} (ht : 0 ≤ t) (hL : t ≤ Real.rpow 2 L) :
    log2E (ENNReal.ofReal t) ≤ (L : EReal) := by
  unfold log2E
  by_cases h0 : ENNReal.ofReal t = 0
  · rw [if_pos h0]; exact bot_le
  · rw [if_neg h0, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]
    have htpos : 0 < t := by
      rcases eq_or_lt_of_le ht with h | h
      · exact absurd (by rw [← h]; simp) h0
      · exact h
    have : Real.logb 2 t ≤ L := by
      calc Real.logb 2 t ≤ Real.logb 2 (Real.rpow 2 L) :=
            Real.logb_le_logb_of_le (by norm_num) htpos hL
        _ = L := by
            show Real.logb 2 ((2 : ℝ) ^ L) = L
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
    exact_mod_cast this


lemma trace_sqrt_sq {B : Type} [Fintype B] [DecidableEq B] {σ : Matrix B B ℂ} (hσ : IsState σ) :
    ∑ y, ∑ y', ‖CFC.sqrt σ y y'‖ ^ 2 = 1 := by
  set T := CFC.sqrt σ
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hTT : T * T = σ := CFC.sqrt_mul_sqrt_self σ hσ.1.nonneg
  have h1 : (Tᴴ * T).trace.re = ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
    simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [← h1, hT.1.eq, hTT, hσ.2, Complex.one_re]

end LQ10

open LeftoverQKD

open LQ10 in
/-- **Proposition 10** (arXiv:2609.38306v1, p. 23), in the classical sampling model of the [TL17]
protocol: Alice's and Bob's outcomes `(A, B)` on `m = k + n` rounds have an arbitrary joint law `P`,
the test set `Π` is a uniform `k`-subset independent of them, `pe` is the event that the test error
rate is `< Q_tol`, and `σ_{XY∧pe}` is the classical branch on the key-round strings `X`, `Y`. For
every `ν ∈ (0, ½ − Q_tol)` with `ε_pe(ν) < Pr[pe]_σ`:
`H^{√ε_pe(ν)}_max(X|Y ∧ pe)_σ ≤ n h(Q_tol + ν)` (B4), `h` the binary entropy (base two). -/
theorem solution (k n : ℕ) (Qtol : ℝ)
    (P : PMF ((Fin (k + n) → Bool) × (Fin (k + n) → Bool))) (ν : ℝ) (hν0 : 0 < ν)
    (hν1 : ν < 1 / 2 - Qtol) (hpe : epsPe k n Qtol ν < peProb Qtol P) :
    smoothHmax (Real.sqrt (epsPe k n Qtol ν).toReal) (peState Qtol P) ≤
      (((n : ℝ) * WildeQIT.binaryEntropy (Qtol + ν) : ℝ) : EReal) := by
  classical
  set μ := (samplingLaw P).toOuterMeasure with hμ
  set pE : (Fin n → Bool) × (Fin n → Bool) → ℝ≥0∞ := fun xy =>
    μ {w | peEvent Qtol w ∧ keyPart w.1.1 w.2 = xy.1 ∧ keyPart w.1.2 w.2 = xy.2} with hpEdef
  have hpE1 : ∀ xy, pE xy ≠ ⊤ := fun xy => ne_top_of_le_ne_top ENNReal.one_ne_top (meas_le_one _ _)
  set p : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun xy => (pE xy).toReal with hpdef
  have hp0 : ∀ xy, 0 ≤ p xy := fun xy => ENNReal.toReal_nonneg
  have hstate : peState Qtol P = diagonal (fun xy => ((p xy : ℝ) : ℂ)) := rfl
  set α := Qtol + ν with hαdef
  set Ωp : (Fin n → Bool) × (Fin n → Bool) → Prop := fun xy => α ≤ (dist xy.1 xy.2 : ℝ) / n
    with hΩdef
  -- probabilities
  have hR1 : ∑ xy, pE xy = peProb Qtol P := by
    have := sum_key P (fun w => peEvent Qtol w) (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    simp only [and_true] at this
    exact this
  have hR2 : ∑ xy ∈ Finset.univ.filter Ωp, pE xy ≤ epsPe k n Qtol ν := by
    rw [sum_key P (fun w => peEvent Qtol w) Ωp]
    exact pe_omega_le k n Qtol ν P
  have hpeP1 : peProb Qtol P ≤ 1 := meas_le_one _ _
  have heps_ne : epsPe k n Qtol ν ≠ ⊤ :=
    ne_top_of_lt (lt_of_lt_of_le hpe (le_trans hpeP1 le_top))
  set r := ∑ xy, p xy with hrdef
  set δ := ∑ xy ∈ Finset.univ.filter Ωp, p xy with hδdef
  set ε := (epsPe k n Qtol ν).toReal with hεdef
  have hr : r = (peProb Qtol P).toReal := by
    rw [hrdef, ← hR1, ENNReal.toReal_sum (fun xy _ => hpE1 xy)]
  have hδε : δ ≤ ε := by
    rw [hδdef, hεdef, ← ENNReal.toReal_sum (fun xy _ => hpE1 xy)]
    exact ENNReal.toReal_mono heps_ne hR2
  have hεr : ε < r := by
    rw [hr]
    exact ENNReal.toReal_strict_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hpeP1) hpe
  have hr1 : r ≤ 1 := by
    rw [hr]; exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hpeP1)
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg (fun xy _ => hp0 xy)
  have hδ1 : δ < 1 := by linarith
  set sm := ∑ xy ∈ Finset.univ.filter (fun xy => ¬ Ωp xy), p xy with hsmdef
  have hsplit : δ + sm = r := Finset.sum_filter_add_sum_filter_not _ _ _
  -- the smoothed state `σ̃`
  set q : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun xy => if Ωp xy then 0 else p xy / (1 - δ)
    with hqdef
  have hq0 : ∀ xy, 0 ≤ q xy := by
    intro xy; simp only [hqdef]; split_ifs
    · exact le_refl _
    · exact div_nonneg (hp0 xy) (by linarith)
  have hqsum : ∑ xy, q xy = sm / (1 - δ) := by
    rw [hsmdef, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    simp only [hqdef]
    by_cases h : Ωp xy
    · rw [if_pos h, if_neg (not_not.mpr h)]
    · rw [if_neg h, if_pos h]
  set σt := diagonal (fun xy => ((q xy : ℝ) : ℂ)) with hσtdef
  have hsub : IsSubnorm σt := by
    refine ⟨Matrix.PosSemidef.diagonal (fun xy => by simp only [Pi.zero_apply]; exact_mod_cast hq0 xy), ?_⟩
    rw [hσtdef, trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
    rw [hqsum, div_le_one (by linarith)]
    linarith
  -- the purified distance
  have hdist : purifiedDist (peState Qtol P) σt ≤ Real.sqrt ε := by
    set u := Real.sqrt (1 - δ) with hudef
    have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hu2 : u ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    have hF : genFidelity (peState Qtol P) σt = u := by
      unfold genFidelity
      rw [hstate, hσtdef, sqrt_diag p hp0, sqrt_diag q hq0, diagonal_mul_diagonal]
      have hprod : (fun xy => ((Real.sqrt (p xy) : ℝ) : ℂ) * ((Real.sqrt (q xy) : ℝ) : ℂ)) =
          fun xy => (((if Ωp xy then 0 else p xy / u) : ℝ) : ℂ) := by
        funext xy
        rw [← Complex.ofReal_mul]
        congr 1
        simp only [hqdef]
        split_ifs
        · simp
        · rw [Real.sqrt_div (hp0 xy), ← hudef, ← mul_div_assoc, Real.mul_self_sqrt (hp0 xy)]
      rw [hprod, traceNorm_diag _ (fun xy => by split_ifs; exact le_refl _; exact div_nonneg (hp0 xy) hu0.le)]
      have hs1 : ∑ xy, (if Ωp xy then 0 else p xy / u) = sm / u := by
        rw [hsmdef, Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun xy _ => ?_)
        by_cases h : Ωp xy
        · rw [if_pos h, if_neg (not_not.mpr h)]
        · rw [if_neg h, if_pos h]
      have htr1 : (diagonal (fun xy => ((p xy : ℝ) : ℂ))).trace.re = r := by
        rw [trace_diagonal, Complex.re_sum]; simp [hrdef]
      have htr2 : (diagonal (fun xy => ((q xy : ℝ) : ℂ))).trace.re = sm / (1 - δ) := by
        rw [trace_diagonal, Complex.re_sum]; simp only [Complex.ofReal_re]; exact hqsum
      rw [hs1, htr1, htr2]
      have h1r : 0 ≤ 1 - r := by linarith
      have hprod2 : (1 - r) * (1 - sm / (1 - δ)) = ((1 - r) / u) ^ 2 := by
        rw [div_pow, hu2]
        have hsm : sm = r - δ := by linarith
        have hne : (1 : ℝ) - δ ≠ 0 := by linarith
        rw [hsm]
        field_simp
        ring
      rw [hprod2, Real.sqrt_sq (div_nonneg h1r hu0.le)]
      rw [← add_div, show sm + (1 - r) = u ^ 2 by rw [hu2]; linarith [hsplit]]
      field_simp
    unfold purifiedDist
    rw [hF, hu2]
    apply Real.sqrt_le_sqrt
    linarith
  -- the max-entropy bound
  have hmax : maxEntropy σt ≤ (((n : ℝ) * WildeQIT.binaryEntropy α : ℝ) : EReal) := by
    unfold maxEntropy
    refine iSup₂_le (fun σ hσ => ?_)
    set M := Real.rpow 2 ((n : ℝ) * WildeQIT.binaryEntropy α) with hMdef
    have hM0 : 0 < M := Real.rpow_pos_of_pos (by norm_num) _
    have hcount : ∀ y, ((Finset.univ.filter fun x => q (x, y) ≠ 0).card : ℝ) ≤ M := by
      intro y
      have hsubs : (Finset.univ.filter fun x => q (x, y) ≠ 0) ⊆
          Finset.univ.filter (fun x : Fin n → Bool => ¬ Ωp (x, y)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro hΩ
        apply hx
        simp only [hqdef, if_pos hΩ]
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsubs)) ?_
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have : (Finset.univ.filter (fun x : Fin 0 → Bool => ¬ Ωp (x, y))).card ≤ 1 := by
          refine (Finset.card_filter_le _ _).trans ?_
          simp
        refine le_trans (Nat.cast_le.mpr this) ?_
        simp [hMdef]
      · by_cases hα : α ≤ 0
        · have hempty : (Finset.univ.filter (fun x : Fin n → Bool => ¬ Ωp (x, y))) = ∅ := by
            apply Finset.filter_false_of_mem
            intro x _
            simp only [hΩdef, not_not]
            have : (0 : ℝ) ≤ (dist x y : ℝ) / n := by positivity
            linarith
          rw [hempty]; simp; exact hM0.le
        · push_neg at hα
          have hsub2 : (Finset.univ.filter (fun x : Fin n → Bool => ¬ Ωp (x, y))) ⊆
              Finset.univ.filter (fun x : Fin n → Bool => (dist x y : ℝ) < n * α) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hΩdef, not_le] at hx ⊢
            have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
            rwa [div_lt_iff₀ hnpos, mul_comm] at hx
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub2)) ?_
          exact ball_card y hα (by linarith)
    rw [hσtdef, sqrt_diag q hq0, sqrt_kron_one hσ.1]
    apply log2E_le (sq_nonneg _)
    have hb := tn_bound q hq0 (CFC.sqrt σ) M hcount
    rw [trace_sqrt_sq hσ, mul_one] at hb
    refine hb.trans ?_
    have hqs : ∑ xy, q xy ≤ 1 := by
      rw [hqsum, div_le_one (by linarith)]; linarith
    calc (∑ xy, q xy) * M ≤ 1 * M := by gcongr
      _ = M := one_mul M
  -- conclusion
  calc smoothHmax (Real.sqrt (epsPe k n Qtol ν).toReal) (peState Qtol P)
      ≤ maxEntropy σt := by
        unfold smoothHmax
        exact iInf₂_le σt ⟨hsub, hdist⟩
    _ ≤ _ := hmax
