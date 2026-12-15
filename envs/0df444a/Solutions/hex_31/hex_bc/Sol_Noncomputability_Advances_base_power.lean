-- Prove2me | solution 1 for Noncomputability.Advances.base_power
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:20:27.734378+00:00
-- url     : https://prove2.me/submissions/745b449d-569a-4d92-b234-e138eef3fd2e

import Definitions.hex_1f.hex_2a.Def_NCPolynomials
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Definitions.hex_e2.hex_6b.Def_NCModel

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

open Noncomputability Noncomputability.Advances
open Filter Topology

theorem solution : ∀ (T : Channel) (R : ℝ) (hR : 0 ≤ R) (m : ℕ),
    Lambda (T.power m) ((↑(m+1:ℕ):ℝ)*R) = (Lambda T R)^(m+1) :=
  @Noncomputability.Advances.base_power
