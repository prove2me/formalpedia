-- Prove2me | solution 1 for Noncomputability.Advances.projection_formula
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:16:59.211592+00:00
-- url     : https://prove2.me/submissions/f37961fa-4a4d-4855-b65b-f9c8c5d1a7b6

import Definitions.hex_1f.hex_2a.Def_NCPolynomials
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Mathlib.Algebra.Polynomial.Taylor

/- Advances.Decay.Product -/
section
/-! # Tensoring spectral witnesses

Spectral projections give lower bounds without choosing any ordering of
eigenvalues. This also handles degeneracies after reindexing a tensor power.
-/
noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open scoped Matrix Kronecker
open Schmidt

variable {I O K J P L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype L]
  {N : KrausChannel I O K} {M : KrausChannel J P L}

omit [DecidableEq O] [DecidableEq P] in
private theorem trace_relabel (e : O ≃ P) (A : Matrix O O ℂ) :
    (A.submatrix e.symm e.symm).trace = A.trace :=
  e.symm.sum_comp fun i => A i i

theorem mass_relabel_le [Nonempty I] (e : Channel.Relabel N M) (d : ℕ) :
    maxMass N d ≤ maxMass M d := by
  apply maxMass_le
  intro v hv s hs
  let ρ := N.output (pureState v hv)
  let u : J → ℂ := v ∘ e.input.symm
  have hu : ∑ j, Complex.normSq (u j) = 1 :=
    (e.input.symm.sum_comp (fun i => Complex.normSq (v i))).trans hv
  have hu' : M.output (pureState u hu) = ρ.reindex e.output := by
    have hh : pureState u hu = (pureState v hv).reindex e.input := DensityMatrix.ext rfl
    rw [hh, e.state]
  obtain ⟨A,hA,ha,ht,_,hw⟩ := spectral_cut_trace ρ s
  let B := A.submatrix e.output.symm e.output.symm
  have hB : B.IsHermitian := hA.submatrix _
  have hb : B * B = B := by
    unfold B
    rw [Matrix.submatrix_mul_equiv, ha]
  have ht' : B.trace = s.card := (trace_relabel e.output A).trans ht
  obtain ⟨t,he,hw'⟩ := projection_weight (M.output (pureState u hu)) B hB hb s.card
    ((card_le_univ s).trans_eq (Fintype.card_congr e.output)) ht'
  apply le_trans _ (mass_le_maxMass M d _ hu t (he.le.trans hs))
  rw [hu'] at hw'
  change ((A.submatrix e.output.symm e.output.symm) *
    (ρ.matrix.submatrix e.output.symm e.output.symm)).trace.re ≤ _ at hw'
  rw [Matrix.submatrix_mul_equiv, trace_relabel, hw, Complex.ofReal_re] at hw'
  rwa [hu']

theorem mass_relabel [Nonempty I] [Nonempty J] (e : Channel.Relabel N M) (d : ℕ) :
    maxMass N d = maxMass M d := le_antisymm (mass_relabel_le e d) (mass_relabel_le e.symm d)

private theorem tensor_mass_witness (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (w : J → ℂ) (hw : ∑ i, Complex.normSq (w i) = 1)
    (s : Finset O) (t : Finset P) (b : ℕ) (h : s.card * t.card ≤ b) :
    (∑ i ∈ s, (N.output (pureState v hv)).weights i) *
    (∑ j ∈ t, (M.output (pureState w hw)).weights j) ≤ maxMass (N.tensor M) b := by
  let ρ := N.output (pureState v hv)
  let σ := M.output (pureState w hw)
  let u : I × J → ℂ := fun ij => v ij.1 * w ij.2
  have hu : ∑ i, Complex.normSq (u i) = 1 := by
    simp only [u,Fintype.sum_prod_type,map_mul, ← mul_sum, hw, mul_one,hv]
  have hu' : (N.tensor M).output (pureState u hu) = ρ.tensor σ := by
    have hh : pureState u hu = (pureState v hv).tensor (pureState w hw) := by
      apply DensityMatrix.ext
      ext i j : 1
      simp only [DensityMatrix.tensor_matrix, pureState, u, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
      ring
    rw [hh, KrausChannel.tensor_output]
  obtain ⟨A,hA,ha,hta,_,hwa⟩ := spectral_cut_trace ρ s
  obtain ⟨B,hB,hb,htb,_,hwb⟩ := spectral_cut_trace σ t
  have hH : (A ⊗ₖ B).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_kronecker,hA.eq,hB.eq]
  have hI : A ⊗ₖ B * A ⊗ₖ B = A ⊗ₖ B := by rw [← Matrix.mul_kronecker_mul,ha,hb]
  have hT : (A ⊗ₖ B).trace = (↑(s.card*t.card:ℕ):ℂ) := by
    rw [Matrix.trace_kronecker,hta,htb,Nat.cast_mul]
  obtain ⟨r,he,hw'⟩ := projection_weight (ρ.tensor σ) _ hH hI _ (by
      rw [Fintype.card_prod]; exact Nat.mul_le_mul (card_le_univ s) (card_le_univ t)) hT
  apply le_trans _ (mass_le_maxMass (N.tensor M) b _ hu r (he.le.trans h))
  rw [hu']
  rw [DensityMatrix.tensor_matrix, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    hwa,hwb,← Complex.ofReal_mul, Complex.ofReal_re] at hw'
  exact hw'

theorem tensor_mass [Nonempty I] [Nonempty J] (d e b : ℕ) (he : 0 < e) (hb : d*e ≤ b) :
    maxMass N d * maxMass M e ≤ maxMass (N.tensor M) b := by
  apply (le_div_iff₀ (maxMass_pos M e he)).mp
  apply maxMass_le
  intro v hv s hs
  rw [le_div_iff₀ (maxMass_pos M e he), mul_comm]
  have hp := sum_nonneg (s := s) fun i _ => (N.output (pureState v hv)).weights_nonneg i
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    simpa using mass_le_maxMass (N.tensor M) b _
      (basis_unit (Classical.arbitrary (I × J))) ∅ (by simp)
  apply (le_div_iff₀ hpos).mp
  apply maxMass_le
  intro w hw t ht
  rw [le_div_iff₀ hpos, mul_comm]
  exact tensor_mass_witness v hv w hw s t b ((Nat.mul_le_mul hs ht).trans hb)

theorem overlap_mul (T : Channel) (R : ℝ) (hR : 0 ≤ R) (m n : ℕ) :
    overlap T R m * overlap T R n ≤ overlap T R (m+n+1) := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  unfold overlap
  rw [mass_relabel (Channel.split T.kraus m n)]
  apply tensor_mass _ _ _ (rankBudget_pos R n)
  unfold rankBudget
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_floor
  rw [Nat.cast_add]
  apply le_trans (add_le_add (Nat.floor_le (by positivity : 0 ≤ (↑(m+1:ℕ):ℝ)*R))
    (Nat.floor_le (by positivity : 0 ≤ (↑(n+1:ℕ):ℝ)*R)))
  push_cast
  exact le_of_eq (by ring)

theorem overlap_power (T : Channel) (R : ℝ) (m n : ℕ) :
    overlap (T.power m) ((↑(m+1:ℕ):ℝ)*R) n = overlap T R (Channel.grouped m n) := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero (T.power m).input := ⟨(T.power m).input_pos.ne'⟩
  unfold overlap
  rw [mass_relabel (T.regroup m n)]
  unfold rankBudget
  rw [Channel.grouped_succ, Nat.cast_mul, mul_assoc, mul_left_comm]

end Noncomputability.Advances
end
end


/- Advances.Decay.Limit -/
section
/-! # A single exponential bound at every blocklength

Fekete's lemma applied to the negative logarithm gives the limit of
the roots and upgrades any eventual geometric bound to all lengths.
-/
noncomputable section
namespace Noncomputability.Advances
open Filter Topology

variable (T : Channel) (R : ℝ)

theorem root_pos (n : ℕ) : 0 < rootOverlap T R n :=
  Real.rpow_pos_of_pos (overlap_pos T R n) _

theorem root_le_one (n : ℕ) : rootOverlap T R n ≤ 1 :=
  Real.rpow_le_one (overlap_pos T R n).le (overlap_le_one T R n) (by positivity)

theorem root_le_base (n : ℕ) : rootOverlap T R n ≤ Lambda T R :=
  le_csSup (show BddAbove (Set.range (rootOverlap T R)) from
    ⟨1, by rintro _ ⟨m,rfl⟩; exact root_le_one T R m⟩) (Set.mem_range_self n)

theorem base_pos : 0 < Lambda T R := (root_pos T R 0).trans_le (root_le_base T R 0)

theorem base_le_one : Lambda T R ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact root_le_one T R n

theorem root_pow (n : ℕ) : (rootOverlap T R n)^(n+1) = overlap T R n := by
  unfold rootOverlap
  rw [← Real.rpow_natCast, ← Real.rpow_mul (overlap_pos T R n).le,
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem overlap_le_pow (n : ℕ) : overlap T R n ≤ (Lambda T R)^(n+1) := by
  rw [← root_pow]
  exact pow_le_pow_left₀ (root_pos T R n).le (root_le_base T R n) _

theorem root_le_of_pow {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : overlap T R n ≤ b^(n+1)) :
    rootOverlap T R n ≤ b := by
  by_contra! he
  exact (pow_lt_pow_left₀ he hb (Nat.succ_ne_zero n)).not_ge ((root_pow T R n).le.trans h)

private def loss : ℕ → ℝ
  | 0 => 0
  | n+1 => -Real.log (overlap T R n)

private theorem loss_subadditive (hR : 0 ≤ R) : Subadditive (loss T R) := by
  intro m n
  cases m with
  | zero => simp [loss]
  | succ m =>
    cases n with
    | zero => simp [loss]
    | succ n =>
      rw [Nat.succ_add,loss,loss,loss]
      have h := Real.log_le_log (mul_pos (overlap_pos T R m) (overlap_pos T R n))
        (overlap_mul T R hR m n)
      rw [Real.log_mul (overlap_pos T R m).ne' (overlap_pos T R n).ne'] at h
      rw [← Nat.add_assoc]
      linarith

theorem root_limit (hR : 0 ≤ R) : Tendsto (rootOverlap T R) atTop (𝓝 (Lambda T R)) := by
  have hs := loss_subadditive T R hR
  have hb : BddBelow (Set.range fun n => loss T R n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_ | n,rfl⟩
    · simp [loss]
    · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos
        (overlap_pos T R n).le (overlap_le_one T R n))) (by positivity)
  have he (n : ℕ) : rootOverlap T R n = Real.exp (-(loss T R (n+1) / (↑(n+1:ℕ):ℝ))) := by
    rw [rootOverlap,Real.rpow_def_of_pos (overlap_pos T R n),loss,neg_div,neg_neg,div_eq_mul_inv]
  have ht : Tendsto (rootOverlap T R) atTop (𝓝 (Real.exp (-hs.lim))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ((hs.tendsto_lim hb).comp (tendsto_add_atTop_nat 1)).neg).congr fun n => (he n).symm
  have eq : Lambda T R = Real.exp (-hs.lim) := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_of_tendsto' ht (root_le_base T R))
    rintro _ ⟨n,rfl⟩
    rw [he,Real.exp_le_exp,neg_le_neg_iff]
    exact hs.lim_le_div hb (n := n+1) (by omega)
  rwa [eq]

theorem base_le_eventual (hR : 0 ≤ R) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, overlap T R n ≤ b^(n+1)) : Lambda T R ≤ b :=
  le_of_tendsto (root_limit T R hR) (h.mono fun _ h => root_le_of_pow T R hb h)

theorem rational_decay_iff : RationalDecay T R ↔ Lambda T R < 1 := by
  constructor
  · rintro ⟨b,hb,hb',hw⟩
    refine lt_of_le_of_lt (b := (b:ℝ)) (csSup_le (Set.range_nonempty _) ?_) (by exact_mod_cast hb')
    rintro _ ⟨n,rfl⟩
    exact root_le_of_pow T R (by positivity) (hw n)
  · intro h
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
    have h0 := base_pos T R
    exact ⟨b,by exact_mod_cast h0.trans hb,by exact_mod_cast hb',
      fun n => (overlap_le_pow T R n).trans (pow_le_pow_left₀ h0.le hb.le _)⟩

theorem base_power (hR : 0 ≤ R) (m : ℕ) :
    Lambda (T.power m) ((↑(m+1:ℕ):ℝ)*R) = (Lambda T R)^(m+1) := by
  have t := ((root_limit T R hR).comp (Channel.grouped_tendsto m)).pow (m+1)
  refine tendsto_nhds_unique (root_limit _ _ (by positivity)) (t.congr fun n => ?_)
  change (rootOverlap T R (Channel.grouped m n))^(m+1) = rootOverlap _ _ n
  apply (pow_left_inj₀ (by exact pow_nonneg (root_pos _ _ _).le _) (root_pos _ _ _).le
    (Nat.succ_ne_zero n)).mp
  rw [← pow_mul, ← Channel.grouped_succ, root_pow, root_pow, overlap_power]

end Noncomputability.Advances
end
end



/- Advances.Decay.PolynomialExpansion -/
section
/-!
# From the grid polynomial to products on low-cardinality subsets

The r-th forward difference at zero is the coefficient of every r-element
subset. The expansion uses only distributivity, so it holds for any matrix P.
-/

noncomputable section
namespace Noncomputability.Advances
open Polynomial Finset
open scoped Matrix

variable {E B : Type} [DecidableEq E] [DecidableEq B] {n : ℕ}

namespace WordExpansion

private def coefficient : ℕ → ℝ[X] → ℝ
  | 0, p => p.eval 0
  | k+1, p => coefficient k (taylor 1 p - p)

private lemma expand (T : Finset (Fin n)) (p : ℝ[X]) :
    p.eval (T.card : ℝ) = ∑ S ∈ T.powerset, coefficient S.card p := by
  induction T using Finset.induction_on generalizing p with
  | empty => simp [coefficient]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi, sum_powerset_insert hi, ← ih p]
    have he : ∑ S ∈ T.powerset, coefficient (insert i S).card p =
        (taylor 1 p - p).eval (T.card : ℝ) := by
      rw [ih (taylor 1 p - p)]
      refine sum_congr rfl fun S hS => ?_
      rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hS h)), coefficient]
    rw [he, eval_sub, taylor_apply, eval_comp, eval_add, eval_X, eval_C, Nat.cast_succ]
    ring

private lemma vanish (k : ℕ) (p : ℝ[X]) (h : p.natDegree < k) :
    coefficient k p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [coefficient]
    cases k with
    | zero =>
      have h0 : p.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero h0, coefficient, eval_sub, taylor_apply, eval_comp,
        eval_C, eval_C, sub_self]
    | succ k =>
      apply ih
      suffices (taylor 1 p - p).natDegree ≤ k by omega
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [coeff_sub]
      rcases (show p.natDegree ≤ i by omega).eq_or_lt with heq | h'
      · rw [← heq, coeff_taylor_natDegree, coeff_natDegree, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt h',
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h'), sub_self]

private lemma split_product (S : Finset (Fin n)) (f g : Fin n → ℂ) :
    (∏ i, if i ∈ S then f i else f i + g i) =
      ∑ T : Finset (Fin n), if S ⊆ T then (∏ i, if i ∈ T then f i else g i) else 0 := by
  let h (i : Fin n) := if i ∈ S then 0 else g i
  calc
    _ = ∏ i, (f i + h i) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [h, hi]
    _ = _ := by
      rw [Fintype.prod_add]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T
      · rw [if_pos hST, ← prod_mul_prod_compl T]
        congr 1
        · exact prod_congr rfl fun i hi => (if_pos hi).symm
        · refine prod_congr rfl fun i hi => ?_
          have ht := mem_compl.mp hi
          rw [if_neg ht]
          exact if_neg fun h' => ht (hST h')
      · obtain ⟨i, hi, ht⟩ := not_subset.mp hST
        rw [if_neg hST, prod_eq_zero (mem_compl.mpr ht) (show h i = 0 from if_pos hi),
          mul_zero]

end WordExpansion

open WordExpansion

theorem pattern_eq_sum_layer (P : Matrix (E × B) (E × B) ℂ) (S : Finset (Fin n)) :
    pattern (1 - P) S = ∑ T : Finset (Fin n), if S ⊆ T then layer P T else 0 := by
  ext x y
  let f (i : Fin n) := (1 - P) (x.1 i, x.2 i) (y.1 i, y.2 i)
  let g (i : Fin n) := P (x.1 i, x.2 i) (y.1 i, y.2 i)
  calc
    _ = ∏ i, if i ∈ S then f i else f i + g i := by
      simp only [pattern, wordMatrix, Matrix.of_apply]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi, f, g]
    _ = _ := by
      rw [split_product, Matrix.sum_apply]
      refine sum_congr rfl fun T _ => ?_
      split
      · simp only [layer, wordMatrix, Matrix.of_apply]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ T <;> simp [hi, f, g]
      · rfl

/-- The filter is a linear combination of products acting on at most s sites. -/
theorem wordFilter_expansion {s : ℕ} (P : Matrix (E × B) (E × B) ℂ)
    (p : ℝ[X]) (hp : p.natDegree ≤ s) :
    ∃ c : Finset (Fin n) → ℂ, wordFilter (n := n) P p =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ s),
        c S • pattern (1-P) S := by
  let c (S : Finset (Fin n)) := (coefficient S.card p : ℂ)
  refine ⟨c, ?_⟩
  calc
    _ = ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
        c S • (if S ⊆ T then layer P T else 0) := by
      unfold wordFilter
      refine sum_congr rfl fun T _ => ?_
      rw [WordExpansion.expand, Complex.ofReal_sum, Finset.sum_smul,
        show T.powerset = univ.filter (fun S => S ⊆ T) by ext; simp,
        sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : S ⊆ T <;> simp [h, c]
    _ = ∑ S : Finset (Fin n), c S • pattern (1-P) S := by
      rw [sum_comm]
      simp only [pattern_eq_sum_layer, Finset.smul_sum]
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      split
      · rfl
      · simp [c, vanish S.card p (by omega)]

end Noncomputability.Advances
end
end


/- Advances.Decay.PolynomialOperator -/
section
/-!
# Spectral layers of a tensor product of projections

The projections onto fixed subsets of failed sites split the identity.
The polynomial filter and its error relative to the all-pass projection
act as scalars on each summand.
-/

noncomputable section
namespace Noncomputability.Advances
open Polynomial Finset
open scoped Matrix

variable {E B : Type} {n : ℕ}

/-- Hermitian local factors give a Hermitian product in the grouped bases. -/
theorem wordMatrix_isHermitian (F : Fin n → Matrix (E × B) (E × B) ℂ)
    (hF : ∀ i, (F i).IsHermitian) : (wordMatrix F).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [wordMatrix, Matrix.of_apply, star_prod]
  exact prod_congr rfl fun i _ => (hF i).apply _ _

theorem wordMatrix_mul [Fintype E] [Fintype B]
    (F G : Fin n → Matrix (E × B) (E × B) ℂ) :
    wordMatrix F * wordMatrix G = wordMatrix fun i => F i * G i := by
  ext x y
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => B)
  simp only [wordMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [← e.sum_comp, Fintype.prod_sum]
  exact sum_congr rfl fun z _ => (prod_mul_distrib).symm

private lemma wordMatrix_zero (F : Fin n → Matrix (E × B) (E × B) ℂ)
    (i : Fin n) (hi : F i = 0) : wordMatrix F = 0 := by
  ext x y
  exact prod_eq_zero (mem_univ i) (by rw [hi]; rfl)

variable [DecidableEq E] [DecidableEq B]

theorem wordMatrix_one :
    wordMatrix (n := n) (fun _ => (1 : Matrix (E × B) (E × B) ℂ)) = 1 := by
  ext x y
  simp only [wordMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h]
    have hw : ∃ i, (x.1 i, x.2 i) ≠ (y.1 i, y.2 i) := by
      by_contra! he
      exact h (Prod.ext (funext fun i => congrArg Prod.fst (he i))
        (funext fun i => congrArg Prod.snd (he i)))
    obtain ⟨i, hi⟩ := hw
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem layer_empty (P : Matrix (E × B) (E × B) ℂ) :
    layer P (∅ : Finset (Fin n)) = wordMatrix (n := n) (fun _ => P) := by
  simp only [layer, notMem_empty, if_false]

theorem layer_isHermitian (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (S : Finset (Fin n)) : (layer P S).IsHermitian := by
  apply wordMatrix_isHermitian
  intro i
  split
  · exact Matrix.isHermitian_one.sub hP
  · exact hP

theorem sum_layer (P : Matrix (E × B) (E × B) ℂ) :
    ∑ S : Finset (Fin n), layer P S = 1 := by
  simpa [pattern, wordMatrix_one] using
    (pattern_eq_sum_layer P (∅ : Finset (Fin n))).symm

variable [Fintype E] [Fintype B]

/-- Different layers are orthogonal and every layer is idempotent. -/
theorem layer_mul_layer (P : Matrix (E × B) (E × B) ℂ) (hi : P * P = P)
    (S T : Finset (Fin n)) :
    layer P S * layer P T = if S = T then layer P S else 0 := by
  unfold layer
  rw [wordMatrix_mul]
  split
  next h =>
    subst T
    apply congrArg wordMatrix
    funext i
    split
    · rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
    · exact hi
  next h =>
    have hw : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! he
      exact h (Finset.ext he)
    obtain ⟨i, hd⟩ := hw
    apply wordMatrix_zero _ i
    by_cases hS : i ∈ S
    · have ht : i ∉ T := fun ht => hd (iff_of_true hS ht)
      rw [if_pos hS, if_neg ht, sub_mul, one_mul, hi, sub_self]
    · have ht : i ∈ T := by by_contra ht; exact hd (iff_of_false hS ht)
      rw [if_neg hS, if_pos ht, mul_sub, mul_one, hi, sub_self]

private lemma sq_norm_as_dot {ι : Type} [Fintype ι] (x : ι → ℂ) :
    ∑ i, ‖x i‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Parseval's identity for the layer decomposition. -/
theorem layer_parseval (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (y : PairWords E B n → ℂ) :
    ∑ S : Finset (Fin n), ∑ i, ‖(layer P S *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  calc
    _ = ∑ S : Finset (Fin n), (star y ⬝ᵥ layer P S *ᵥ y).re := by
      refine sum_congr rfl fun S _ => ?_
      rw [sq_norm_as_dot, Matrix.star_mulVec, (layer_isHermitian P hP S).eq,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, layer_mul_layer P hi, if_pos rfl]
    _ = _ := by
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, sum_layer,
        Matrix.one_mulVec, sq_norm_as_dot]

theorem layer_mul_wordFilter (P : Matrix (E × B) (E × B) ℂ) (hi : P * P = P)
    (S : Finset (Fin n)) (p : ℝ[X]) :
    layer P S * wordFilter P p = ((p.eval (S.card : ℝ) : ℝ) : ℂ) • layer P S := by
  rw [wordFilter, Matrix.mul_sum, sum_eq_single S]
  · rw [Matrix.mul_smul, layer_mul_layer P hi, if_pos rfl]
  · intro T _ ht
    rw [Matrix.mul_smul, layer_mul_layer P hi, if_neg (Ne.symm ht), smul_zero]
  · simp

private lemma layer_error (P : Matrix (E × B) (E × B) ℂ) (hi : P * P = P)
    (p : ℝ[X]) (S : Finset (Fin n)) (y : PairWords E B n → ℂ) :
    layer P S *ᵥ (wordFilter P p *ᵥ y - wordMatrix (fun _ => P) *ᵥ y) =
      ((p.eval (S.card : ℝ) - (if S.card = 0 then 1 else 0) : ℝ) : ℂ) •
        (layer P S *ᵥ y) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    layer_mul_wordFilter P hi, ← layer_empty, layer_mul_layer P hi, Matrix.smul_mulVec,
    Complex.ofReal_sub, sub_smul]
  by_cases hs : S = ∅ <;> simp [hs]

/-- A uniform scalar error estimate on the grid gives the same operator estimate. -/
theorem wordFilter_error (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (p : ℝ[X]) (δ : ℝ)
    (hδ : ∀ i : ℕ, i ≤ n → ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) ^ 2 ≤ δ)
    (y : PairWords E B n → ℂ) :
    ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
      δ * ∑ i, ‖y i‖ ^ 2 := by
  change ∑ i, ‖(wordFilter P p *ᵥ y - wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤ _
  rw [← layer_parseval P hP hi, ← layer_parseval P hP hi y, Finset.mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [layer_error P hi, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sub_sq_comm]
  exact mul_le_mul_of_nonneg_right (hδ S.card (by simpa using S.card_le_univ))
    (sq_nonneg _)

/-- The operator approximation is uniform over input vectors, including vectors
entangled across uses. -/
theorem wordFilter_exponential (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n : ℝ)⌋₊ ∧ ∀ y : PairWords E B n → ℂ,
      ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
        Real.exp (-(n : ℝ) * v ^ 2 / 2) * ∑ i, ‖y i‖ ^ 2 := by
  obtain ⟨p, hp, hδ⟩ := discrete_projection_exponential n v hn hv hv'
  exact ⟨p, hp, wordFilter_error P hP hi p _ hδ⟩

end Noncomputability.Advances
end
end


/- Advances.Decay.Dilation -/
section
/-! # The rational projection problem and the spectral overlap -/
noncomputable section
namespace Noncomputability.Advances
open Finset
open scoped Matrix

theorem uniform_iff (T : Channel) (R b : ℝ) :
    UniformBound (rangeProj T) R b ↔ Lambda T R ≤ b := by
  constructor
  · rintro ⟨hb, hall⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact root_le_of_pow T R hb ((overlap_le_iff T R n _ (pow_nonneg hb _)).mpr (hall n))
  · intro h
    have hb := (base_pos T R).le.trans h
    refine ⟨hb,fun n => (overlap_le_iff T R n _ (pow_nonneg hb _)).mp ?_⟩
    exact (overlap_le_pow T R n).trans (pow_le_pow_left₀ (base_pos T R).le h _)

theorem projection_formula (T : Channel) (R : ℝ) :
    let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
      Matrix.of fun p i => T.kraus.kraus p.2 p.1 i
    projectionBase (V * Vᴴ) R = Lambda T R := by
  change sInf {b | UniformBound (rangeProj T) R b} = Lambda T R
  have he : {b | UniformBound (rangeProj T) R b} = Set.Ici (Lambda T R) :=
    Set.ext fun b => uniform_iff T R b
  rw [he,csInf_Ici]

theorem projection_unit {d e : ℕ} {P : Bipartite d e} (hP : P.IsHermitian)
    (hi : P * P = P) (R : ℝ) : UniformBound P R 1 := by
  refine ⟨zero_le_one,fun n y hy _ => ?_⟩
  simp only [Complex.normSq_eq_norm_sq] at hy ⊢
  rw [one_pow, ← hy, ← layer_parseval P hP hi y, ← layer_empty]
  exact single_le_sum (f := fun S : Finset (Fin (n+1)) => ∑ i, ‖(layer P S *ᵥ y) i‖ ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ ∅)

theorem projection_bounds {d e : ℕ} {P : Bipartite d e} (hP : P.IsHermitian)
    (hi : P * P = P) (R : ℝ) : 0 ≤ projectionBase P R ∧ projectionBase P R ≤ 1 := by
  have h : 1 ∈ {b | UniformBound P R b} := projection_unit hP hi R
  have lb : 0 ∈ lowerBounds {b | UniformBound P R b} := fun _ hb => hb.1
  exact ⟨le_csInf ⟨_,h⟩ lb,csInf_le ⟨_,lb⟩ h⟩

theorem rangeProj_ne_zero (T : Channel) : rangeProj T ≠ 0 := by
  intro h
  have hx : (stinespring T)ᴴ * rangeProj T * stinespring T = 1 := by
    rw [rangeProj, ← Matrix.mul_assoc, stinespring_isometry, Matrix.one_mul,
      stinespring_isometry]
  rw [h,Matrix.mul_zero, Matrix.zero_mul] at hx
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  exact zero_ne_one hx

end Noncomputability.Advances
end
end

open Noncomputability Noncomputability.Advances
open scoped Matrix

theorem solution : ∀ (T : Channel) (R : ℝ),
    let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
      Matrix.of fun p i => T.kraus.kraus p.2 p.1 i
    projectionBase (V * Vᴴ) R = Lambda T R :=
  @Noncomputability.Advances.projection_formula
