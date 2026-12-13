-- Prove2me | Definitions.hex_6c.hex_bb.Def_ECMask
-- name    : ECMask
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:45:07.369745+00:00
-- url     : https://prove2.me/theorems/6cbb381d-58c6-58e3-b1df-f1ed68d3a709
-- title:
--   Uniform bounds for the ordered mask channel
-- statement:
--   The good-form estimate applies to every positive blocklength of the ordered mask product, including inputs entangled across uses. Full-rank approximation removes the restriction to invertible input states. Counting the exceptional forms bounds the number of sites that remain to be charged.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.MaskAction, CapacityGap.FlagEntropy, CapacityGap.CollisionAffinity, CapacityGap.DeterministicCatalogueMask, CapacityGap.CatalogueSharpMoment. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_b3.hex_05.Def_ECContinuity
import Definitions.hex_44.hex_16.Def_ECWeyl
import Definitions.hex_d4.hex_10.Def_DVContact

/- CapacityGap.MaskAction -/
section
/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/
noncomputable section
namespace Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]
open Channels

variable {d : Type*} [Fintype d] [DecidableEq d]
/-- The diagonal block for a reported mask equals its Bernoulli probability
times the output of the conditional Kraus channel. -/
theorem maskChannel_block (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (b : Fin m → Bool) (X : Matrix d d ℂ) (i j : d) :
    ((Flagged.maskChannel r hr₀ hr₁ U).map X) (b,i) (b,j) =
      (Tilt.maskMass r b : ℂ) * ((conditionalChannel b U).map X) i j := by
  classical
  let A (y : Fin m → ZMod p) := ((U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ) i j
  let g (b' : Fin m → Bool) (y : Fin m → ZMod p) : ℂ :=
    if b' = b then ((∏ k, ((if b' k then r else 1-r) / (p:ℝ))) : ℝ) * A (erase b' y) else 0
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => ZMod p)
  rw [Flagged.maskChannel, Flagged.independentChannel, Flagged.channel_entry, if_pos rfl]
  change (∑ x : Fin m → Bool × ZMod p, g (E x).1 (E x).2) = _
  rw [E.sum_comp (fun z => g z.1 z.2), Fintype.sum_prod_type]
  have fixed (a : Fin m → Bool) :
      (∑ y, g a y) = if a = b then
        ∑ y, ((∏ k, ((if a k then r else 1-r)/(p:ℝ))) : ℝ) * A (erase a y) else 0 := by
    by_cases h : a = b <;> simp [g, h]
  simp_rw [fixed]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_div_distrib]
  simp [Tilt.maskMass, A, div_eq_mul_inv, mul_assoc]

end Nonadditivity.MaskAction
end
end

/- CapacityGap.FlagEntropy -/
section
/-! Entropy and Holevo bounds for the actual reported mask, including the
classical flag entropy, which cancels between signals and their average. -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]

variable {p m : ℕ} [NeZero p]
theorem mask_holevo [Nonempty d] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (R : ℝ)
    (h : ∀ ρ : DensityMatrix d, (∑ b, Tilt.maskMass r b * (Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) ≤ R) :
    (Flagged.maskChannel r hr0 hr1 U).holevo ≤ R := by
  let w := Tilt.maskMass (m := m) r
  have hw (b) : 0 ≤ w b := Finset.prod_nonneg fun i _ => by split <;> linarith
  have sum : ∑ b, w b = 1 := by simpa [w,Tilt.maskMass] using Tilt.supportSurvival r (∅ : Finset (Fin m))
  have entropy (ρ : DensityMatrix d) := entropy_of_flags w hw sum
    (fun b => (MaskAction.conditionalChannel b U).output ρ) ((Flagged.maskChannel r hr0 hr1 U).output ρ)
    (fun b => MaskAction.maskChannel_block r hr0 hr1 U b ρ.matrix) (by
      intro f g hfg i j
      simp only [KrausChannel.output_matrix, Flagged.maskChannel, Flagged.independentChannel,
        Flagged.channel_entry, if_neg hfg])
  let u := shannon w + Real.log (Fintype.card d)
  have k (A : ℝ) : ∑ b, w b * A = A := by rw [← Finset.sum_mul, sum, one_mul]
  have hh := range_holevo (Flagged.maskChannel r hr0 hr1 U) (u-R) u (fun ρ => by
    rw [entropy ρ]
    have lo := h ρ
    change (∑ b, w b * _) ≤ R at lo
    simp only [mul_sub, Finset.sum_sub_distrib, k] at lo
    have up := Finset.sum_le_sum (s := Finset.univ) (fun b _ => mul_le_mul_of_nonneg_left
      (((MaskAction.conditionalChannel b U).output ρ).vonNeumann_le_log_dim) (hw b))
    rw [k] at up
    dsimp [u]; constructor <;> linarith only [lo,up])
  linarith only [hh]

end Nonadditivity.FlagEntropy
end
end

/- CapacityGap.CollisionAffinity -/
section
noncomputable section
namespace Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology
/-- A uniform bound on a finite averaged output entropy deficit extends from
positive-definite inputs to all density matrices at the same blocklength.
The approximation sequence and its rate may depend on the input. -/
theorem entropy_bound_of_full_rank {d I F : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype I] [Fintype F] (T : F → KrausChannel d d I) (w : F → ℝ) (B R : ℝ)
    (hf : ∀ ρ : Entropy.DensityMatrix d, ρ.matrix.PosDef →
      (∑ f, w f*(B-((T f).output ρ).vonNeumann)) ≤ R) (ρ : Entropy.DensityMatrix d) :
    (∑ f, w f*(B-((T f).output ρ).vonNeumann)) ≤ R := by
  classical
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2
    simp
  let μ := QIT.State.maximallyMixed d
  let r (n : ℕ) := QIT.State.regularizedWithState (FlagEntropy.toState ρ) μ (ε n) (hε n).le (hε1 n)
  let a (n : ℕ) : Entropy.DensityMatrix d := ⟨(r n).matrix,(r n).pos,(r n).trace_eq_one⟩
  have hp (n : ℕ) : (a n).matrix.PosDef := QIT.State.regularizedWithState_posDef_of_noise
    _ _ QIT.State.maximallyMixed_posDef (hε n).le (hε1 n) (hε n)
  have h1 : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Filter.Tendsto (fun n => (ε n : ℂ)) Filter.atTop (nhds 0) := by
    simpa using! (Complex.continuous_ofReal.tendsto (0:ℝ)).comp h1
  have hleft : Filter.Tendsto (fun n => (((1:ℝ)-ε n : ℝ):ℂ)) Filter.atTop (nhds (1:ℂ)) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,sub_zero] using
      ((tendsto_const_nhds (x := (1:ℂ))).sub hc)
  have hm : Filter.Tendsto (fun n => (a n).matrix) Filter.atTop (nhds ρ.matrix) := by
    simpa only [one_smul,zero_smul,add_zero] using! (hleft.smul_const ρ.matrix).add (hc.smul_const μ.matrix)
  have hstate (f : F) : Filter.Tendsto (fun n => FlagEntropy.toState ((T f).output (a n))) Filter.atTop
      (nhds (FlagEntropy.toState ((T f).output ρ))) := by
    apply (QIT.State.isEmbedding_matrix.tendsto_nhds_iff).2
    exact ((LinearMap.continuous_of_finiteDimensional (T f).linearMap).tendsto ρ.matrix).comp hm
  have he (f : F) : Filter.Tendsto (fun n => ((T f).output (a n)).vonNeumann) Filter.atTop
      (nhds ((T f).output ρ).vonNeumann) := by
    have h := ((QIT.State.vonNeumann_continuous.tendsto (FlagEntropy.toState ((T f).output ρ))).comp (hstate f)).mul_const (Real.log 2)
    simpa only [Function.comp_apply,FlagEntropy.toState_entropy] using h
  have hall := tendsto_finsetSum (Finset.univ : Finset F) (fun f _ =>
    (Filter.Tendsto.const_mul (w f) ((tendsto_const_nhds (x := B)).sub (he f))))
  exact le_of_tendsto' hall (fun n => hf (a n) (hp n))

end Nonadditivity.Collision
end
end

/- CapacityGap.DeterministicCatalogueMask -/
section
/-! The mask entropy estimate applied to the actual ordered Kraus product and its powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling Entropy Finset
open scoped Matrix ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

private def maskOutputs :
    ((Fin (n*m) → Bool) × (Fin n → d)) ≃ (Fin n → (Fin m → Bool) × d) :=
  (((ChartPresentation.reshape Bool n m).prodCongr (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

/-- A single flat mask channel on the tensor Weyl system has exactly the
Kraus table of the individual mask channels, including all flags and samples. -/
def maskTable (l : ℝ) (lo : 0≤l) (hi : l≤1) (S : Fin n → System p m d) :
    ProductTable (.ofKraus (Flagged.maskChannel l lo hi (productSystem S).U))
      (fun j => Flagged.maskChannel l lo hi (S j).U) where
  i := Equiv.refl _
  o := maskOutputs
  k := ChartPresentation.reshape _ n m
  entries k a y := by
    obtain ⟨A,x⟩ := a
    let K := Bool × ZMod p
    let sample (c : K) := (if c.1 then l else 1-l)/(p:ℝ)
    let word (c : K) : ZMod p := if c.1 then 0 else c.2
    let E := ChartPresentation.reshape K n m
    let F := ChartPresentation.reshape Bool n m
    let w j := ∏ i, sample (E k j i)
    have pw : (∏ i, sample (k i)) = ∏ j, w j := by
      rw [← finProdFinEquiv.prod_comp (fun i => sample (k i)), Fintype.prod_prod_type]
      rfl
    have wpos j : 0 ≤ w j := Finset.prod_nonneg (fun i _ => div_nonneg
      (by split <;> linarith) (Nat.cast_nonneg p))
    have ff (j : Fin n) : F (Prod.fst ∘ k) j = Prod.fst ∘ E k j := rfl
    change (Flagged.maskChannel l lo hi (productSystem S).U).kraus k (A,x) y =
      ∏ j, (Flagged.maskChannel l lo hi (S j).U).kraus (E k j) (F A j,x j) (y j)
    simp only [Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus]
    erw [TensorFlags.flagged_kraus]
    change (if Prod.fst ∘ k = A then (Real.sqrt (∏ i, sample (k i)) : ℂ) *
      (∏ j, ((S j).U (word ∘ E k j) : Matrix d d ℂ) (x j) (y j)) else 0) =
      ∏ j, if Prod.fst ∘ E k j = F A j then (Real.sqrt (w j) : ℂ) *
        ((S j).U (word ∘ E k j) : Matrix d d ℂ) (x j) (y j) else 0
    rw [pw, Real.sqrt_prod _ (fun j _ => wpos j), Complex.ofReal_prod]
    by_cases he : Prod.fst ∘ k = A
    · subst A
      simp only [ff, if_true, prod_mul_distrib]
    · have ffne : ∃ j, Prod.fst ∘ E k j ≠ F A j := by
        by_contra! all
        exact he (F.injective (funext all))
      obtain ⟨j,hj⟩ := ffne
      rw [if_neg he]
      exact (Finset.prod_eq_zero (mem_univ j) (if_neg hj)).symm

/-- A bound on the mask deficit of every full-rank input gives the normalized
Holevo rate for the ordered block product. Each use repeats its actual local Weyl systems. -/
theorem ordered_mask_rate (S : Fin n → System p m d) (l : ℝ) (lo : 0≤l) (hi : l≤1)
    (r : ℕ) (R : ℝ) :
    let repeated (j : Fin ((r+1)*n)) := S (finProdFinEquiv.symm j).2
    (∀ ρ : DensityMatrix (Fin ((r+1)*n) → d), ρ.matrix.PosDef →
      MaskDerivative.mean (deficit (productSystem repeated) ρ) l ≤ (((r+1)*n*m : ℕ):ℝ)*R) →
    normalizedPowerHolevo (channelProduct
      (List.ofFn fun j => .ofKraus (Flagged.maskChannel l lo hi (S j).U))).channel r ≤
      ((n*m:ℕ):ℝ)*R / Real.log 2 := by
  intro repeated hf
  let T := channelProduct (List.ofFn fun j => FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi (S j).U))
  let t := (Classical.choice (table_list (fun j => Flagged.maskChannel l lo hi (S j).U))).power r
  have e := (tableRelabel t (maskTable l lo hi repeated)).chi_eq
  let U := (productSystem repeated).U
  have hraw : (Flagged.maskChannel l lo hi U).holevo ≤ (((r+1)*n*m : ℕ):ℝ)*R := by
    apply FlagEntropy.mask_holevo
    apply Collision.entropy_bound_of_full_rank
    exact hf
  change (blockChannel T r).chi = (Flagged.maskChannel l lo hi U).holevoBits at e
  change (blockChannel T r).chi/((r+1 : ℕ):ℝ) ≤ _
  rw [e, KrausChannel.holevoBits_def]
  apply (div_le_iff₀ (by positivity)).2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  apply hraw.trans_eq
  push_cast
  field_simp [(Real.log_pos one_lt_two).ne']

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueSharpMoment -/
section
/-! The same strengthened norm controls both physical channels. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency CoreTensor BlockCoordinates
open scoped Classical Matrix Kronecker Matrix.Norms.L2Operator

variable {p b n : ℕ} [Fact p.Prime]

theorem sharp_threshold_exp (hb : 0 < b) (α : ℝ) :
    sharpNormThreshold p b α =
      Real.exp ((b:ℝ)*(Real.log (1+((p:ℝ)-1)*α^2)/2 + 4*Real.log p/Real.sqrt b)) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have base : 0 < 1+((p:ℝ)-1)*α^2 := by positivity
  have bp : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have rp := Real.sqrt_pos.mpr bp
  have expo : (b:ℝ)*(4*Real.log p/Real.sqrt b) = Real.log p*(4*Real.sqrt b) := by
    rw [←mul_div_assoc,div_eq_iff rp.ne']
    calc
      _ = 4*Real.log p*(b:ℝ) := by ring
      _ = 4*Real.log p*(Real.sqrt b)^2 := by rw [Real.sq_sqrt bp.le]
      _ = _ := by ring
  rw [sharpNormThreshold,Real.rpow_def_of_pos (lt_trans zero_lt_one hp),mul_add,expo,Real.exp_add,
    Real.exp_nat_mul,Real.exp_half,Real.exp_log base,mul_comm]

theorem sharp_doubled_norm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (J : Forms p b) (X : Representation (ChartCore.matrix J).toBilin' d) (two : (2:ZMod p) ≠ 0)
    {α : ℝ} (ok : ‖RandomMoment.radialOperator J α‖ ≤ sharpNormThreshold p b α) :
    ‖∑ v, ((α:ℂ)^(univ.filter (fun i => v i ≠ 0)).card) • ((X.W v) ⊗ₖ (X.W v)ᴴ)‖ ≤
      sharpNormThreshold p b α := by
  rw [RandomMoment.doubled_norm_eq_regular J X.W two X.zero _ X.adjoint X.trace]
  · exact ok
  · intro v w; simpa only [PhysicalWeyl.alternating_eq] using X.mul v w

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem sharp_product_moment (J : Fin n → UpperPairs (Fin b) → ZMod p)
    (X : ∀ j, Representation (ChartCore.matrix (J j)).toBilin' d)
    (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) (hm : 0 < b)
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) q.u‖ ≤ sharpNormThreshold p b q.u) (ρ : Entropy.DensityMatrix (Fin n → d)) :
    let Y := manyRepresentation (fun j => (ChartCore.matrix (J j)).toBilin') X
    (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) ≤
      Real.exp (((n*b:ℕ):ℝ)*(4*Real.log p/Real.sqrt b + Real.log (1+q.k*q.u^2)/2)) := by
  intro Y
  let w (v : Fin b → ZMod p) := q.u^(univ.filter (fun i => v i ≠ 0)).card
  let C := sharpNormThreshold p b q.u
  let B j := ∑ v, (w v : ℂ) • ((X j).W v ⊗ₖ ((X j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian := Moment.doubled_isHermitian w (X j).W
    (fun v => by simp [w]) (X j).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ C := by
    simpa only [B,w,Complex.ofReal_pow] using sharp_doubled_norm (J j) (X j) two (pass j)
  have tensor := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (X j).W)
    herm bound ρ
  let f (vs : Fin n → Fin b → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (vs j))).trace
  have sumEq : (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) =
      ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n:=n) (m:=b) q.u]
    exact (blocks (p:=p) n b).toEquiv.sum_comp f
  rw [sumEq]
  apply tensor.trans_eq
  rw [Fintype.card_fin,show C = _ from sharp_threshold_exp hm q.u,← Real.exp_nat_mul,q.k_eq,Nat.cast_mul]
  congr 1
  ring

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueCurrentFrame -/
section
/-! Core frames for the exact Weyl realizations of the 336 catalogue.
The row-query estimate separately receives the sharp list bound on the
regular query blocks and arbitrary conditional row laws. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset LocalChart DeterministicFrequency

variable {p : ℕ} [Fact p.Prime]

private theorem currentCore (a : WeylBlock p) (two : (2:ZMod p) ≠ 0)
    (q : QualitativeParameters.Bounds p) (ok : CurrentPasses q.u q.l (upper p a.form)) :
    ∃ C : (Fin a.size → Bool) → Finset (Fin a.size), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical a.bilinear
        (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin a.size)) (C b)) = ⊥) ∧
      MaskDerivative.mean (NonadditiveMeanCore.added C) q.l ≤ Real.sqrt a.size := by
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  obtain ⟨C,inc,reg,h⟩ := NonadditiveMeanCore.complete_of_mean a.bilinear
    (ChartCore.matrix_isAlt _ two).isRefl a.nondegenerate.1 hl ok.2.1
  refine ⟨C,inc,reg,?_⟩
  have one := h 1
  rwa [NonadditiveMeanCore.block_mean C inc, Nat.cast_one, one_mul, one_mul] at one

/-- Physical frame built from the same form and Weyl table as each channel.
The structural list field also covers unused colorings, with the alphabet's
trivial full-word count. The query estimate uses the separate bound below. -/
def currentFrame (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) : RecoveryFrame p a.size where
  J := upper p a.form
  R := Fin (p^(a.size/2))
  two_ne_zero := two
  regular_form := a.nondegenerate
  physical := a.weyl two
  cardinality := Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size,two_mul]⟩
  C := (currentCore a two q ok).choose
  contains := (currentCore a two q ok).choose_spec.1
  core_regular := (currentCore a two q ok).choose_spec.2.1
  wordCount := p^a.size
  wordCount_pos := pow_pos (Fact.out : p.Prime).pos _
  lists := by
    intro c _ D _
    exact (Finset.card_le_univ _).trans (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _)))

theorem current_frame_mean (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) :
    MaskDerivative.mean (NonadditiveMeanCore.added (currentFrame a two q ok).C) q.l ≤ Real.sqrt a.size :=
  (currentCore a two q ok).choose_spec.2.2

theorem current_frame_lists (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) :
    NonadditiveList.OnWeightedForm (currentFrame a two q ok).J (NonadditiveList.weightedWordCutoff p) := ok.2.2

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueWideMaskRate -/
section
/-! Apply the heterogeneous deficit to every positive blocklength of the mask product. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open PhysicalSprinkling DeterministicFrequency ActualConsequences Channels RegularizedHolevo Entropy
open scoped ComplexOrder Matrix
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1400000 in
theorem wide_passing_mask_rate {h n : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) (large : 2*sharpHalfWidth p ≤ 2*h) (hn : 0<n)
    (A : Fin n → Form (ZMod p) (2*h)) (pass : ∀ j, CurrentPasses q.u q.l (upper p (A j))) (r : ℕ) :
    let xs := List.ofFn fun j => (⟨h,A j⟩ : WeylBlock p)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct xs two q.l lo hi).channel r ≤
      ((n*(2*h):ℕ):ℝ) * (q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 + 4*QIT.log2 p/Real.sqrt (2*h) - sharpShortfall p) := by
  intro xs lo hi
  let b := 2*h
  let D := Fin (p^(b/2))
  let a (j : Fin n) := (⟨h,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b D := (a j).system two
  let η := 4*Real.log p/Real.sqrt (b:ℝ)
  let R := q.l*q.theta - Real.log (1+q.k*q.u^2)/2 + η - Real.log 2*sharpShortfall p
  have raw := ordered_mask_rate S q.l lo hi r R
  have fact : maskProduct xs two q.l lo hi = channelProduct
      (List.ofFn (fun j => (a j).mask two q.l lo hi)) := by
    simp [maskProduct,xs,a,Function.comp_def]
  rw [fact]
  apply le_trans (raw ?_)
  · change ((n*b:ℕ):ℝ) * R / Real.log 2 ≤ _
    apply le_of_eq
    dsimp only [R,η,b]
    rw [q.k_eq,q.theta_eq,q.root_eq]
    unfold QIT.log2
    push_cast
    field_simp [(Real.log_pos one_lt_two).ne']
  · intro ρ _
    let N := (r+1)*n
    let piece (j : Fin N) := a (finProdFinEquiv.symm j).2
    let J (j : Fin N) : RandomForm.UpperPairs (Fin b) → ZMod p := upper p (piece j).form
    let sharp (j : Fin N) : CurrentPasses q.u q.l (J j) := pass _
    let F (j : Fin N) : LocalChart.RecoveryFrame p b := currentFrame (piece j) two q (sharp j)
    let B (j : Fin N) : LinearMap.BilinForm (ZMod p) (Fin b → ZMod p) := (ChartCore.matrix (J j)).toBilin'
    let X (j : Fin N) : CoreTensor.Representation (B j) D := (piece j).weyl two
    let Y := manyRepresentation (n:=N) (m:=b) (d:=D) B X
    have hd := Dilation.word_card p b (even_two_mul h)
    have hb : 0 < b := (by decide : 0<400).trans_le (wide_width_scale big large).2.2
    have hη : 0 ≤ η := div_nonneg (by linarith only [big]) (Real.sqrt_nonneg _)
    have hraw := DeterministicEntropy.Physical.wide_mask_deficit F two Y (BlockCoordinates.cardinality N hd)
      q (by rwa [q.L_eq]) hb (Nat.mul_pos (Nat.succ_pos _) hn) large ρ η hη
      (fun j => current_frame_mean (piece j) two q (sharp j)) (fun j => (sharp j).2.2)
      (sharp_product_moment J X two q hb (fun j => (sharp j).1) ρ)
    have he := many_system_eq (n:=N) (m:=b) (d:=D) B (fun j => ChartCore.matrix_isAlt (J j) two)
      (fun j => (piece j).nondegenerate) X two hd
    let value (T : System p (N*b) (Fin N → D)) := MaskDerivative.mean (deficit T ρ) q.l
    exact (congrArg value he.symm).le.trans hraw

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueCurrentFrequency -/
section
/-! Count the union of the norm, mask-completion and list failures under
conditioning on nonsingularity. The application supplies the norm tail. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator
/-- Among nonsingular forms, the exceptional fraction satisfies the catalogue
bound. This estimate holds simultaneously for arbitrary weighted row laws at the 336 cutoff. -/
theorem current_failure_fraction {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (large : 400 ≤ b) (even : Even b) {α l : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hl : l ∈ Set.Icc 0 1) :
    let N := (ChartCore.singular (ZMod p) b)ᶜ
    (((N.filter (fun J => ¬CurrentPasses α l J)).card:ℝ)/N.card) ≤ 8/Real.sqrt b := by
  intro N
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 3 ≤ (p:ℝ) := by linarith only [big,Real.log_le_sub_one_of_pos ppos]
  have bpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have two := odd_characteristic big
  let bad := N.filter (fun J => ¬CurrentPasses α l J)
  have sub : bad ⊆ univ.filter (fun J => ¬CurrentPasses α l J) := filter_subset_filter _ (subset_univ _)
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) totalpos.le).trans
      (current_unconditioned_failure big large even ha hl)
  have nons : 1/2 ≤ (N.card:ℝ)/total := by
    have singular := NonadditiveForm.singular_fraction (show 0 < b by omega) even two
    have phalf : (p:ℝ)/((p:ℝ)^2-1) ≤ 1/2 := by
      apply (div_le_iff₀ (by nlinarith only [sq_nonneg ((p:ℝ)-2),huge])).2
      nlinarith only [sq_nonneg ((p:ℝ)-2),huge]
    have H := singular.trans phalf
    change _ / total ≤ _ at H
    simp only [N,card_compl,Nat.cast_sub (card_le_univ _)]
    change 1/2 ≤ (total-_) / total
    rw [sub_div,div_self totalpos.ne']
    linarith
  have half := (le_div_iff₀ totalpos).mp nons
  have Npos : 0 < (N.card:ℝ) := by linarith
  change (bad.card:ℝ) / N.card ≤ _
  apply le_trans _ (show 6*(b:ℝ)⁻¹ ≤ 8 / Real.sqrt b from ?_)
  · apply (div_le_iff₀ Npos).2
    have H := (div_le_iff₀ totalpos).mp sumFrac
    have K := mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ 6*(b:ℝ)⁻¹)
    linarith only [K,H]
  · have sqrtB : Real.sqrt b ≤ b := by
      apply (Real.sqrt_le_iff).2
      have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      exact ⟨bpos.le, by simpa [pow_two] using mul_le_mul_of_nonneg_right one bpos.le⟩
    rw [div_eq_mul_inv]
    have := inv_anti₀ (Real.sqrt_pos.2 bpos) sqrtB
    nlinarith only [this, inv_pos.mpr (Real.sqrt_pos.2 bpos)]

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueCurrentSites -/
section
/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

def currentBlockBad (α l : ℝ) (a : WeylBlock p) : Bool :=
  decide (a.half=1 ∨ ¬CurrentPasses α l (upper p a.form))

def currentExceptional (p H : ℕ) [Fact p.Prime] (α l : ℝ) : ℕ :=
  (univ.filter (fun i => ¬sitePasses p H (CurrentPasses α l) i)).card

def currentKept (p H : ℕ) [Fact p.Prime] (α l : ℝ) : ℕ :=
  (univ.filter (sitePasses p H (CurrentPasses α l))).card

theorem current_partition (p H : ℕ) [Fact p.Prime] (α l : ℝ) :
    currentKept p H α l + currentExceptional p H α l = 2*H := by
  simpa [currentKept,currentExceptional] using card_filter_add_card_filter_not (s:=univ)
    (sitePasses p H (CurrentPasses α l))

private theorem sum_block_weights (H : ℕ) (w : WeylBlock p → ℕ) :
    ((orderedBlocks p H).map w).sum =
      copies p H * ∑ k : Fin (count p (halfWidth p H)), w ⟨halfWidth p H,catalogue p _ k⟩ +
      paddingPairs p H * w ⟨1,paddingForm p⟩ := by
  simp [orderedBlocks, List.map_flatten, List.sum_flatten, List.sum_replicate, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

private theorem filtered_block_weights {α : Type*} (L : List α) (w : α → ℕ) (P : α → Bool) :
    ((L.filter P).map w).sum = (L.map (fun a => if P a then w a else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases ha : P a <;> simp [ha, ih]

/-- The factors removed in the product estimate carry exactly the exceptional
coordinate count obtained from the ambient matrix. -/
theorem current_filtered_size (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    (((orderedBlocks p H).filter (currentBlockBad α l)).map WeylBlock.size).sum = currentExceptional p H α l := by
  let h := halfWidth p H
  have he := exceptional_sites p H (CurrentPasses α l)
  rw [currentExceptional, he, filtered_block_weights, sum_block_weights]
  have hn : h ≠ 1 := ne_of_gt wide
  change copies p H * (∑ k : Fin (count p h), if currentBlockBad α l ⟨h,catalogue p h k⟩ then 2*h else 0) +
    paddingPairs p H*(if currentBlockBad α l ⟨1,paddingForm p⟩ then 2*1 else 0) = _
  simp only [currentBlockBad, decide_eq_true_eq, hn, false_or, true_or, ↓reduceIte, Nat.mul_one]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [count_filtered_ranks p h (fun J => ¬CurrentPasses α l J)]
  dsimp only [h]
  simp only [Nat.cast_id]
  ring

private theorem uniform_wide_list {h : ℕ} {P : WeylBlock p → Prop} (xs : List (WeylBlock p))
    (hu : ∀ a ∈ xs, a.half = h ∧ P a) :
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      xs = List.ofFn (fun j => ⟨h,A j⟩) ∧ ∀ j, P ⟨h,A j⟩ := by
  induction xs with
  | nil => exact ⟨0, Fin.elim0, rfl, fun j => j.elim0⟩
  | cons a xs ih =>
    obtain ⟨t,A⟩ := a
    obtain ⟨ht,ok⟩ := hu ⟨t,A⟩ List.mem_cons_self
    change t = h at ht
    subst t
    obtain ⟨n,T,he,ok'⟩ := ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))
    refine ⟨n+1, Fin.cons A T, ?_, Fin.cases ok (fun j => ok' j)⟩
    rw [List.ofFn_succ, he]
    rfl

private theorem sum_current_partition (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool) :
    ((xs.filter (fun a => !bad a)).map WeylBlock.size).sum +
      ((xs.filter bad).map WeylBlock.size).sum = (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases he : bad a <;> simp [he] <;> omega

theorem current_presentation (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    let h := halfWidth p H
    let kept := (orderedBlocks p H).filter (fun a => !currentBlockBad α l a)
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      kept = List.ofFn (fun j => ⟨h,A j⟩) ∧
      (∀ j, CurrentPasses α l (upper p (A j))) ∧ n*(2*h) = currentKept p H α l := by
  intro h kept
  have uniform (a : WeylBlock p) (ha : a ∈ kept) : a.half = h ∧ CurrentPasses α l (upper p a.form) := by
    refine ⟨?_, by
      have passing := (List.mem_filter.mp ha).2
      by_contra fail
      simp [currentBlockBad,fail] at passing⟩
    have mem := (List.mem_filter.mp ha).1
    have pass := (List.mem_filter.mp ha).2
    simp only [orderedBlocks, List.mem_append, List.mem_flatten, List.mem_replicate] at mem
    rcases mem with ⟨s,⟨_,rfl⟩,hs⟩ | ⟨_,rfl⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      rfl
    · simp [currentBlockBad] at pass
  obtain ⟨n,A,he,ok⟩ := uniform_wide_list kept uniform
  refine ⟨n,A,he,ok,?_⟩
  have count := sum_current_partition (orderedBlocks p H) (currentBlockBad α l)
  rw [current_filtered_size H wide α l, ordered_size] at count
  change (kept.map WeylBlock.size).sum + _ = _ at count
  rw [he] at count
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, WeylBlock.size, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at count
  have all := current_partition p H α l
  omega

/-- Select the same ordered schedule at either stated threshold. -/
theorem selected_current_width (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    2*sharpHalfWidth p ≤ 2*halfWidth p H := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  exact Nat.mul_le_mul_left 2 (width_eventually three size)

/-- Bad catalogue blocks and the tail together use at most 9/√b of the sites. -/
theorem current_exceptional_fraction (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let b := 2*halfWidth p H
    0 < 2*H ∧ (currentExceptional p H α l:ℝ)/(2*H:ℕ) ≤ 9/Real.sqrt b := by
  intro b
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  have eligible := selected_current_width big size
  have wide : 400 ≤ b := (wide_width_scale big eligible).2.2
  have nonempty : 0 < halfWidth p H := by dsimp [b] at wide; omega
  have countPos : 0 < count p (halfWidth p H) := (pow_pos (by decide : 0<2) _).trans_le (count_lower p three _)
  have fit : b ≤ (2*H).sqrt := (Nat.le_mul_of_pos_right b countPos).trans (width_fits p H)
  have bpos : 0 < b := by omega
  have mpos := bpos.trans_le (fit.trans (Nat.sqrt_le_self _))
  have realPos : (0:ℝ) < (2*H:ℕ) := by exact_mod_cast mpos
  have rootPos : 0 < Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr bpos)
  have rest := exceptional_site_fraction p H three nonempty (CurrentPasses α l)
    (current_failure_fraction big wide (even_two_mul _) ha hl)
  refine ⟨mpos,rest.trans ?_⟩
  have rle : Real.sqrt (b:ℝ) ≤ (b:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have one : 1 ≤ (b:ℝ) := by exact_mod_cast bpos
    constructor
    · positivity
    · nlinarith only [mul_nonneg (Nat.cast_nonneg b : (0:ℝ)≤b) (sub_nonneg.mpr one)]
  have countFit : Real.sqrt (b:ℝ) ≤ ((2*H).sqrt:ℝ) := rle.trans (by exact_mod_cast fit)
  have square : ((2*H).sqrt:ℝ)^2 ≤ (2*H:ℕ) := by exact_mod_cast Nat.sqrt_le' (2*H)
  have tail : ((2*H).sqrt:ℝ)/(2*H:ℕ) ≤ 1/Real.sqrt (b:ℝ) := by
    rw [div_le_div_iff₀ realPos rootPos,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left countFit (Nat.cast_nonneg (2*H).sqrt),square]
  change 8/Real.sqrt (b:ℝ) + _ ≤ 9/Real.sqrt (b:ℝ)
  linarith only [tail,show 9/Real.sqrt (b:ℝ)=8/Real.sqrt b+1/Real.sqrt b by ring]

theorem current_good_positive (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) : 0 < currentKept p H α l := by
  have ⟨mpos,h⟩ := current_exceptional_fraction big size ha hl
  have large := (wide_width_scale big (selected_current_width big size)).2.2
  have root : 20 ≤ Real.sqrt ((2*halfWidth p H:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast large)
  by_contra! empty
  have eq : currentExceptional p H α l = 2*H := by have := current_partition p H α l; omega
  rw [eq,div_self (by exact_mod_cast mpos.ne')] at h
  have bad := (le_div_iff₀ (by linarith only [root])).mp h
  linarith only [root,bad]

end Nonadditivity.DeterministicCatalogue
end
end


