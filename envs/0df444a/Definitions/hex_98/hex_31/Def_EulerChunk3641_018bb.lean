-- Prove2me | Definitions.hex_98.hex_31.Def_EulerChunk3641_018bb
-- name    : EulerChunk3641_018bb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:30:46.926007+00:00
-- url     : https://prove2.me/theorems/98311e3a-3cef-5a4d-ba62-0d245a99fe08
-- title:
--   EulerChunk3641_018bb
-- statement:
--   EulerChunk3641_018bb is the next chunk of the Euler equation development (POST-SEQUENCE row108, order idx124, pred 018ba row107), importing only the published server module Def_EulerChunk3641_018ba. It carries 6 EulerChunkUnit sections preserved verbatim from the canonical chunk_018bb modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018ba (PUBLISHED run486 3rd poll, job ce820dcc, tid 7ca211b5, server sha 4349af8c); all 123 canonical imports stripped (sole-L1 successor per keeper report-018bbstaging.md COMPLETE pre-stage, no header-repair recorded, body byte-identical from first section EulerChunkUnit, exactly 1 import line); FULL expanded guard ZERO including comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix-reg/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate486 own olean-deleted rebuild EXIT0 Built 3.6s WALL 4.86s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted), FULL64 recomputed fresh == keeper metadata.

import Definitions.hex_7c.hex_a2.Def_EulerChunk3641_018ba

section EulerChunkUnit

/-! Ordinary spatial L² tensor bounds imply the actual classical label
Sobolev word bounds. The finite Sobolev order contributes only a fixed
polynomial amplitude and one fixed enlargement of the radius. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory EulerSmoothLimit EulerMeanClassicalWordBounds
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def HasJetBound (A : SmoothL2Field V) (C R : ℝ) : Prop :=
  ∀ n, ‖A.jetLp n‖ ≤ C*R^n*(n.factorial : ℝ)^2

theorem norm_jetLp (A : SmoothL2Field V) (n : ℕ) :
    ‖A.jetLp n‖ = (eLpNorm (iteratedFDeriv ℝ n A.field) 2 volume).toReal :=
  Lp.norm_toLp _ _

theorem hasJetBound_iff (A : SmoothL2Field V) (C R : ℝ) :
    A.HasJetBound C R ↔ ∀ n,
      (eLpNorm (iteratedFDeriv ℝ n A.field) 2 volume).toReal ≤
        C*R^n*(n.factorial : ℝ)^2 := by
  simp only [HasJetBound,norm_jetLp]

theorem HasJetBound.mono {A : SmoothL2Field V} {C R D S : ℝ}
    (h : A.HasJetBound C R) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hCD : C ≤ D) (hRS : R ≤ S) : A.HasJetBound D S := by
  intro n
  exact (h n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hCD (pow_le_pow_left₀ hR hRS n) (pow_nonneg hR n) (hC.trans hCD))
    (sq_nonneg _))

theorem HasJetBound.add {A B : SmoothL2Field V} {C D R : ℝ}
    (hA : A.HasJetBound C R) (hB : B.HasJetBound D R) :
    (addField A B).HasJetBound (C+D) R := by
  intro n
  rw [jetLp_addField]
  exact (norm_add_le _ _).trans ((add_le_add (hA n) (hB n)).trans_eq (by ring))

theorem classicalBlockSize_of_jet_bound {ι : Type*} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (q : ℕ) (A : SmoothL2Field Space) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : A.HasJetBound C R) (n : ℕ) :
    classicalBlockSize directions q A.toLp A.translation_contDiff n ≤
      sobolevCoefficientAmplitude ι q R C*
        (sobolevCoefficientRadius ι R)^n*(n.factorial : ℝ)^2 := by
  apply (classicalBlockSize_eq directions q A.toLp A.translation_contDiff n).trans_le
  have hc := coefficientBlock_of_tensor_bound directions hd q
    (fun a : Space => translation a A.toLp) A.translation_contDiff R C hR hC
    (fun j a => (A.norm_iteratedFDeriv_translation_le j a).trans
      (by simpa only [majorant,Nat.add_zero,mul_assoc] using hb j)) n 0
  have hp : (1 : ℝ) ≤ (2 : ℝ)^q := one_le_pow₀ (by norm_num)
  have hle : block directions q (fun a : Space => translation a A.toLp) n 0 ≤
      coefficientBlock directions q (fun a : Space => translation a A.toLp) n 0 := by
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hp
      (block_nonneg directions q (fun a : Space => translation a A.toLp) n 0))
  exact hle.trans (by simpa only [majorant,Nat.add_zero,mul_assoc] using hc)

theorem hasLabelBound_of_jet_bound (A : SmoothL2Field Space) (C R K : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : A.HasJetBound C R)
    (hamp : sobolevCoefficientAmplitude (Fin 3) 6 R C ≤ K)
    (hrad : sobolevCoefficientRadius (Fin 3) R ≤ K) :
    EulerPacketParentLabelBounds.HasLabelBound K A := by
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 3) R hR
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 3) 6 R C hR hC
  intro n
  have h := classicalBlockSize_of_jet_bound EulerPacketParentLabelBounds.direction
    (by intro i; simp [EulerPacketParentLabelBounds.direction]) 6 A C R hC hR hb n
  apply h.trans
  have hpow := pow_le_pow_left₀ hr hrad n
  have hm := mul_le_mul hamp hpow (pow_nonneg hr n) (ha.trans hamp)
  simpa only [pow_succ,mul_comm K] using
    mul_le_mul_of_nonneg_right hm (sq_nonneg (n.factorial : ℝ))

end EulerLpTranslation.SmoothL2Field
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A factorial-square bound for the partitions in Faà di Bruno's formula

The estimate is uniform in the order.  Extending a partition either creates a
singleton or increases one old part, so the factorial-square weight grows by
at most `(n + 1)^2 * (x + 2)`.  This avoids replacing every derivative in the
composition formula by the largest derivative bound.
-/

noncomputable section

open scoped BigOperators

namespace EulerGevreyComposition

variable {n : ℕ}

lemma sum_partSize (c : OrderedFinpartition n) :
    ∑ i, c.partSize i = n := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr c.equivSigma

lemma sum_partSize_real (c : OrderedFinpartition n) :
    ∑ i, (c.partSize i : ℝ) = n := by
  exact_mod_cast sum_partSize c

lemma sum_partSize_succ_sq_le (c : OrderedFinpartition n) :
    ∑ i, ((c.partSize i : ℝ) + 1)^2 ≤ 2 * ((n : ℝ) + 1)^2 := by
  have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
  calc
    _ ≤ ∑ i, ((n : ℝ) + 1) * ((c.partSize i : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (c.partSize i : ℝ) ≤ n := by exact_mod_cast c.partSize_le i
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ (c.partSize i : ℝ) + 1 by positivity)]
    _ = ((n : ℝ) + 1) * ((n : ℝ) + c.length) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_partSize_real]
      simp
    _ ≤ _ := by nlinarith

def factorialProduct (c : OrderedFinpartition n) : ℝ :=
  ∏ i, ((c.partSize i).factorial : ℝ)

def partitionWeight (x : ℝ) (c : OrderedFinpartition n) : ℝ :=
  x^c.length * ((c.length.factorial : ℝ) * factorialProduct c)^2

def partitionSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ c : OrderedFinpartition n, partitionWeight x c

lemma partitionWeight_nonneg (x : ℝ) (hx : 0 ≤ x) (c : OrderedFinpartition n) :
    0 ≤ partitionWeight x c := by
  unfold partitionWeight
  positivity

lemma factorialProduct_extendLeft (c : OrderedFinpartition n) :
    factorialProduct c.extendLeft = factorialProduct c := by
  change (∏ i : Fin (c.length+1),
    (Nat.factorial (Fin.cons (α := fun _ => ℕ) 1 c.partSize i) : ℝ)) =
    ∏ i : Fin c.length, ((c.partSize i).factorial : ℝ)
  rw [Fin.prod_univ_succ]
  simp

lemma factorialProduct_extendMiddle (c : OrderedFinpartition n) (i : Fin c.length) :
    factorialProduct (c.extendMiddle i) =
      ((c.partSize i : ℝ) + 1) * factorialProduct c := by
  change (∏ j : Fin c.length,
    ((Function.update c.partSize i (c.partSize i+1) j).factorial : ℝ)) =
      ((c.partSize i : ℝ) + 1) * ∏ j : Fin c.length, ((c.partSize j).factorial : ℝ)
  have he : (fun j : Fin c.length =>
      ((Function.update c.partSize i (c.partSize i+1) j).factorial : ℝ)) =
      fun j => (if j = i then (c.partSize i : ℝ) + 1 else 1) *
        ((c.partSize j).factorial : ℝ) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Nat.factorial_succ]
    · simp [h]
  rw [he, Finset.prod_mul_distrib]
  simp

lemma partitionWeight_extendLeft (x : ℝ) (c : OrderedFinpartition n) :
    partitionWeight x c.extendLeft =
      (x * ((c.length : ℝ) + 1)^2) * partitionWeight x c := by
  simp only [partitionWeight, OrderedFinpartition.extendLeft_length,
    factorialProduct_extendLeft, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  ring

lemma partitionWeight_extendMiddle (x : ℝ) (c : OrderedFinpartition n) (i : Fin c.length) :
    partitionWeight x (c.extendMiddle i) =
      ((c.partSize i : ℝ) + 1)^2 * partitionWeight x c := by
  simp only [partitionWeight, OrderedFinpartition.extendMiddle_length,
    factorialProduct_extendMiddle]
  ring

lemma partitionSum_succ (n : ℕ) (x : ℝ) :
    partitionSum (n+1) x =
      ∑ c : OrderedFinpartition n,
        (x * ((c.length : ℝ) + 1)^2 + ∑ i, ((c.partSize i : ℝ) + 1)^2) *
          partitionWeight x c := by
  unfold partitionSum
  rw [← (OrderedFinpartition.extendEquiv n).sum_comp]
  simp only [Fintype.sum_sigma, Fintype.sum_option, OrderedFinpartition.extendEquiv_apply,
    OrderedFinpartition.extend_none, OrderedFinpartition.extend_some,
    partitionWeight_extendLeft, partitionWeight_extendMiddle, ← Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma partitionSum_succ_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    partitionSum (n+1) x ≤ ((n : ℝ) + 1)^2 * (x+2) * partitionSum n x := by
  rw [partitionSum_succ, partitionSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
  have hs : ((c.length : ℝ) + 1)^2 ≤ ((n : ℝ) + 1)^2 := by gcongr
  apply mul_le_mul_of_nonneg_right _ (partitionWeight_nonneg x hx c)
  calc
    _ ≤ x * ((n : ℝ) + 1)^2 + 2 * ((n : ℝ) + 1)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hs hx) (sum_partSize_succ_sq_le c)
    _ = _ := by ring

/-- The entire factorial-square Faà di Bruno partition sum has one fixed
exponential radius, independent of the differentiation order. -/
theorem partitionSum_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    partitionSum n x ≤ (x+2)^n * (n.factorial : ℝ)^2 := by
  induction n with
  | zero =>
    simp [partitionSum, partitionWeight, factorialProduct,
      OrderedFinpartition.default_eq]
  | succ n ih =>
    calc
      _ ≤ ((n : ℝ) + 1)^2 * (x+2) * partitionSum n x :=
        partitionSum_succ_le n x hx
      _ ≤ ((n : ℝ) + 1)^2 * (x+2) * ((x+2)^n * (n.factorial : ℝ)^2) := by
        gcongr
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

end EulerGevreyComposition
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Composition preserves the Gevrey-two factorial bound

The inner function is only bounded in positive derivative orders, allowing
unbounded coordinate changes such as a flow on all of Euclidean space.
The Faà di Bruno partition estimate gives the fixed output radius
`R * (B*S + 2)`, independently of the derivative order.
-/

noncomputable section

open scoped BigOperators ContDiff

namespace EulerGevreyComposition

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma partition_bound_factorization {n : ℕ} (c : OrderedFinpartition n)
    (A B R S : ℝ) :
    (A * S^c.length * (c.length.factorial : ℝ)^2) *
        (∏ i, B * R^(c.partSize i) * ((c.partSize i).factorial : ℝ)^2) =
      A * R^n * partitionWeight (B*S) c := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_partSize, Finset.prod_pow]
  unfold partitionWeight factorialProduct
  rw [mul_pow]
  ring

/-- A factorial-square bound for a formal Taylor composition, using exactly the
derivatives that occur in its order-`n` Faà di Bruno formula. -/
theorem norm_taylorComp_le
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F)
    (n : ℕ) (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hq : ∀ j ≤ n, ‖q j‖ ≤ A * S^j * (j.factorial : ℝ)^2)
    (hp : ∀ j, 0 < j → j ≤ n → ‖p j‖ ≤ B * R^j * (j.factorial : ℝ)^2) :
    ‖q.taylorComp p n‖ ≤ A * (R*(B*S+2))^n * (n.factorial : ℝ)^2 := by
  have hterm (c : OrderedFinpartition n) :
      ‖q.compAlongOrderedFinpartition p c‖ ≤ A * R^n * partitionWeight (B*S) c := by
    calc
      _ ≤ ‖q c.length‖ * ∏ i, ‖p (c.partSize i)‖ :=
        c.norm_compAlongOrderedFinpartition_le _ _
      _ ≤ (A * S^c.length * (c.length.factorial : ℝ)^2) *
          (∏ i, B * R^(c.partSize i) * ((c.partSize i).factorial : ℝ)^2) := by
        apply mul_le_mul (hq _ c.length_le)
        · apply Finset.prod_le_prod
          · intro i _
            exact norm_nonneg _
          · intro i _
            exact hp _ (c.partSize_pos i) (c.partSize_le i)
        · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
        · positivity
      _ = _ := partition_bound_factorization c A B R S
  calc
    _ ≤ ∑ c : OrderedFinpartition n, ‖q.compAlongOrderedFinpartition p c‖ :=
      norm_sum_le _ _
    _ ≤ ∑ c : OrderedFinpartition n, A * R^n * partitionWeight (B*S) c :=
      Finset.sum_le_sum (fun c _ => hterm c)
    _ = A * R^n * partitionSum n (B*S) := by
      rw [partitionSum, Finset.mul_sum]
    _ ≤ A * R^n * ((B*S+2)^n * (n.factorial : ℝ)^2) := by
      exact mul_le_mul_of_nonneg_left (partitionSum_le n (B*S) (mul_nonneg hB hS))
        (mul_nonneg hA (pow_nonneg hR n))
    _ = _ := by rw [mul_pow]; ring

/-- The actual derivative of a composition obeys a Gevrey-two bound with a
single fixed radius.  Only finite jets at the two relevant points are needed. -/
theorem norm_iteratedFDeriv_comp_gevrey_at
    (f : E → F) (g : F → G) (n : ℕ) (x : E)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hgjet : ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A * S^j * (j.factorial : ℝ)^2)
    (hfjet : ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R^j * (j.factorial : ℝ)^2) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      A * (R*(B*S+2))^n * (n.factorial : ℝ)^2 := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  exact norm_taylorComp_le (ftaylorSeries ℝ g (f x)) (ftaylorSeries ℝ f x)
    n A B R S hA hB hR hS hgjet hfjet

/-- Uniform all-order composition bound.  In particular the output radius
does not grow with `n` and the outer amplitude remains linear. -/
theorem norm_iteratedFDeriv_comp_gevrey
    (f : E → F) (g : F → G) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hgjet : ∀ j y, ‖iteratedFDeriv ℝ j g y‖ ≤ A * S^j * (j.factorial : ℝ)^2)
    (hfjet : ∀ j, 0 < j → ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * R^j * (j.factorial : ℝ)^2)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      A * (R*(B*S+2))^n * (n.factorial : ℝ)^2 := by
  apply norm_iteratedFDeriv_comp_gevrey_at f g n x
    (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out)
    A B R S hA hB hR hS
  · exact fun j _ => hgjet j (f x)
  · exact fun j hj _ => hfjet j hj x

end EulerGevreyComposition
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual physical graph field is smooth. Its ordinary spatial
derivative tensors are bounded by cylinder derivative words, with an
explicit polynomial frequency loss. -/

noncomputable section

namespace EulerCylinderPhysicalTensor

open Set MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderCoordinates EulerCylinderSobolev EulerGraphPullback
  EulerGraphPressurePotential EulerSobolev
open scoped ContDiff

def graphCoordinates (k : ℝ) (m : Vector3) : Vector3 →L[ℝ] Domain 4 :=
  coordinateEquiv.symm.toContinuousLinearMap.comp (graphMap k m)

@[simp] theorem coordinateEquiv_graphCoordinates (k : ℝ) (m x : Vector3) :
    coordinateEquiv (graphCoordinates k m x) = graphMap k m x :=
  coordinateEquiv.apply_symm_apply _

def frequencyFactor (k : ℝ) (m : Vector3) : ℝ :=
  ‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+|k| * ‖m‖)

theorem frequencyFactor_nonneg (k : ℝ) (m : Vector3) : 0 ≤ frequencyFactor k m := by
  unfold frequencyFactor
  positivity

theorem graphMap_norm_le (k : ℝ) (m : Vector3) : ‖graphMap k m‖ ≤ 1+|k| * ‖m‖ := by
  apply (graphMap k m).opNorm_le_bound (by positivity)
  intro x
  rw [graphMap_apply,Prod.norm_def]
  apply max_le
  · nlinarith [norm_nonneg x,mul_nonneg (abs_nonneg k) (norm_nonneg m)]
  · have hi := norm_inner_le_norm (𝕜 := ℝ) m x
    rw [norm_mul,Real.norm_eq_abs]
    calc
      |k| * ‖inner ℝ m x‖ ≤ |k| * (‖m‖*‖x‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg k)
      _ ≤ (1+|k| * ‖m‖)*‖x‖ := by nlinarith [norm_nonneg x]

theorem graphCoordinates_norm_le (k : ℝ) (m : Vector3) :
    ‖graphCoordinates k m‖ ≤ frequencyFactor k m :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (graphMap_norm_le k m) (norm_nonneg _))

variable (P : ℝ) [Fact (0 < P)]

def physicalField (k : ℝ) (m : Vector3) (f : LiftDomain P → Vector3) : Vector3 → Vector3 :=
  fun x => f (cylinderGraph P k m x)

omit [Fact (0 < P)] in
theorem physicalField_eq_euclidean (k : ℝ) (m : Vector3) (f : LiftDomain P → Vector3) :
    physicalField P k m f = euclideanLift P f 0 ∘ graphCoordinates k m := by
  funext x
  simp only [Function.comp_apply,euclideanLift,coordinateEquiv_graphCoordinates,
    localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add,graphMap_apply,physicalField,cylinderGraph]

omit [Fact (0 < P)] in
theorem physicalField_contDiff (k : ℝ) (m : Vector3) (f : LiftDomain P → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) :
    ContDiff ℝ ∞ (physicalField P k m f) := by
  rw [physicalField_eq_euclidean]
  exact (euclideanLift_smooth P f hf 0).comp (graphCoordinates k m).contDiff

omit [Fact (0 < P)] in
theorem physicalTensor_norm_le (k : ℝ) (m : Vector3) (f : LiftDomain P → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (n : ℕ) (x : Vector3) :
    ‖iteratedFDeriv ℝ n (physicalField P k m f) x‖ ≤
      frequencyFactor k m ^ n *
        ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖ := by
  have ht := euclideanLift_tensor_norm_le P n f hf 0 (graphCoordinates k m x)
  have he (w : Fin n → Fin 4) :
      euclideanLift P (iteratedFieldDerivative P w f) 0 (graphCoordinates k m x) =
        iteratedFieldDerivative P w f (cylinderGraph P k m x) :=
    (congrFun (physicalField_eq_euclidean P k m (iteratedFieldDerivative P w f)) x).symm
  simp_rw [he] at ht
  rw [physicalField_eq_euclidean,
    (graphCoordinates k m).iteratedFDeriv_comp_right (euclideanLift_smooth P f hf 0) x ENat.LEInfty.out]
  have hc := (iteratedFDeriv ℝ n (euclideanLift P f 0) (graphCoordinates k m x)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => graphCoordinates k m)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (euclideanLift P f 0) (graphCoordinates k m x)‖*
        ‖graphCoordinates k m‖^n := hc
    _ ≤ (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖)*
        frequencyFactor k m^n :=
      mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) (graphCoordinates_norm_le k m) n)
        (by positivity) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    _ = _ := mul_comm _ _

end EulerCylinderPhysicalTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-! Ordinary derivative tensors of the actual graph field lie in spatial
L², with explicit frequency loss and the genuine graph-word norms. -/

noncomputable section

namespace EulerCylinderPhysicalTensor

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSobolev EulerGraphPressurePotential
open scoped ContDiff ENNReal NNReal

variable (P : ℝ) (k : ℝ) (m : Vector3)
  (f : LiftDomain P → Vector3)
  (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (n : ℕ)
  (u : (Fin n → Fin 4) → Lp Vector3 2 (volume : Measure Vector3))
  (hu : ∀ w, (u w : Vector3 → Vector3) =ᵐ[volume]
    fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x))

include hu in
theorem graphWord_memLp (w : Fin n → Fin 4) :
    MemLp (fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x)) 2 volume :=
  (memLp_congr_ae (hu w)).1 (Lp.memLp (u w))

include hf hu in
theorem physicalTensor_memLp :
    MemLp (iteratedFDeriv ℝ n (physicalField P k m f)) 2 volume := by
  have hs : MemLp (fun x => ∑ w : Fin n → Fin 4,
      ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖) 2 volume :=
    memLp_finsetSum _ (fun w _ => (graphWord_memLp P k m f n u hu w).norm)
  have hm := hs.const_mul (frequencyFactor k m^n)
  have hc : Continuous (iteratedFDeriv ℝ n (physicalField P k m f)) :=
    (physicalField_contDiff P k m f hf).continuous_iteratedFDeriv ENat.LEInfty.out
  apply hm.of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (frequencyFactor_nonneg k m) n)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))]
  exact physicalTensor_norm_le P k m f hf n x

def physicalTensorLp : Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3) :=
  (physicalTensor_memLp P k m f hf n u hu).toLp (iteratedFDeriv ℝ n (physicalField P k m f))

theorem physicalTensorLp_ae :
    (physicalTensorLp P k m f hf n u hu : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m f) :=
  (physicalTensor_memLp P k m f hf n u hu).coeFn_toLp

theorem physicalTensorLp_norm_le :
    ‖physicalTensorLp P k m f hf n u hu‖ ≤ frequencyFactor k m^n * ∑ w, ‖u w‖ := by
  let β : ℝ≥0 := ⟨frequencyFactor k m^n,pow_nonneg (frequencyFactor_nonneg k m) n⟩
  have hA : eLpNorm (iteratedFDeriv ℝ n (physicalField P k m f)) 2 volume ≤
      (β : ℝ≥0∞)*eLpNorm (fun x => ∑ w : Fin n → Fin 4,
        ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖) 2 volume := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    filter_upwards [] with x
    apply NNReal.coe_le_coe.mp
    change ‖iteratedFDeriv ℝ n (physicalField P k m f) x‖ ≤
      (frequencyFactor k m^n)*‖∑ w : Fin n → Fin 4,
        ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact physicalTensor_norm_le P k m f hf n x
  have he : (fun x => ∑ w : Fin n → Fin 4,
      ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖) =
      ∑ w : Fin n → Fin 4, (fun x => ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖) := by
    funext x
    simp only [Finset.sum_apply]
  rw [he] at hA
  have hB := eLpNorm_sum_le (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) =>
    (graphWord_memLp P k m f n u hu w).1.norm) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp only [eLpNorm_norm] at hB
  have hfinit : (β : ℝ≥0∞) * ∑ w : Fin n → Fin 4,
      eLpNorm (fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x)) 2 volume ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.sum_ne_top.2 (fun w _ => (graphWord_memLp P k m f n u hu w).eLpNorm_ne_top)
  have hm : (β : ℝ≥0∞)*eLpNorm
      (∑ w : Fin n → Fin 4, (fun x => ‖iteratedFieldDerivative P w f (cylinderGraph P k m x)‖)) 2 volume ≤
      (β : ℝ≥0∞)*∑ w : Fin n → Fin 4,
        eLpNorm (fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x)) 2 volume := by
    gcongr
  have hR := ENNReal.toReal_mono hfinit (hA.trans hm)
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_sum (fun w _ => (graphWord_memLp P k m f n u hu w).eLpNorm_ne_top)] at hR
  have hn (w : Fin n → Fin 4) :
      (eLpNorm (fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x)) 2 volume).toReal = ‖u w‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hu w)]
  have hβ : (β : ℝ) = frequencyFactor k m^n := rfl
  rw [hβ] at hR
  simpa only [physicalTensorLp,Lp.norm_toLp,hn] using hR

end EulerCylinderPhysicalTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-! Canonical spatial fields and all their actual derivative tensors are
in physical L². Their bounds have only explicit polynomial frequency loss. -/

noncomputable section

namespace EulerCylinderPhysicalTensor

open InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderCoordinates

def physicalPhase (P k : ℝ) (m : Vector3) (x : Vector3) : AddCircle P :=
  (k*inner ℝ m x : ℝ)

theorem physicalPhase_continuous (P k : ℝ) (m : Vector3) :
    Continuous (physicalPhase P k m) :=
  (AddCircle.continuous_mk' P).comp (continuous_const.mul (continuous_const.inner continuous_id))

theorem frequencyFactor_le_linear (k : ℝ) (hk : 1 ≤ k) (m : Vector3) :
    frequencyFactor k m ≤
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖))*k := by
  unfold frequencyFactor
  rw [abs_of_nonneg (by linarith)]
  have h := mul_le_mul_of_nonneg_left (by nlinarith : 1+k*‖m‖ ≤ (1+‖m‖)*k)
    (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap)
  exact h.trans_eq (mul_assoc _ _ _).symm

end EulerCylinderPhysicalTensor

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev
  EulerMetricTransport EulerCylinderPhysicalTensor EulerGraphPressurePotential
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : EulerAllOrderCorrectionData.FieldTower P T)
  (k : ℝ) (m : Vector3)

def physicalPointField (t : Icc (0 : ℝ) T) : Vector3 → Vector3 :=
  physicalField P k m (A.pointField t)

theorem physicalPointField_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (A.physicalPointField k m t) :=
  physicalField_contDiff P k m (A.pointField t) (A.pointField_smooth t)

theorem physicalTensor_memLp (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp (iteratedFDeriv ℝ n (A.physicalPointField k m t)) 2 volume :=
  EulerCylinderPhysicalTensor.physicalTensor_memLp P k m (A.pointField t) (A.pointField_smooth t) n
    (fun w => A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w => A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)

def physicalTensorValue (n : ℕ) (t : Icc (0 : ℝ) T) :
    Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3) :=
  physicalTensorLp P k m (A.pointField t) (A.pointField_smooth t) n
    (fun w => A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w => A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)

theorem physicalTensorValue_ae (n : ℕ) (t : Icc (0 : ℝ) T) :
    (A.physicalTensorValue k m n t : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (A.physicalPointField k m t) :=
  physicalTensorLp_ae P k m (A.pointField t) (A.pointField_smooth t) n _ _

theorem physicalTensorValue_norm_le (n : ℕ) (t : Icc (0 : ℝ) T) :
    ‖A.physicalTensorValue k m n t‖ ≤ frequencyFactor k m^n * (4 : ℝ)^n *
      Real.sqrt (2/P+2*P)*‖A.realization (n+1) t‖ := by
  let θ := physicalPhase P k m
  have hθ := physicalPhase_continuous P k m
  have hP : 0 < P := Fact.out
  have hC : 0 ≤ 2/P+2*P := by positivity
  have hw (w : Fin n → Fin 4) :
      ‖A.canonicalGraphWordPath θ hθ n w t‖ ≤
        Real.sqrt (2/P+2*P)*‖A.realization (n+1) t‖ := by
    have h := Real.le_sqrt_of_sq_le (A.canonicalGraphWordPath_norm_sq_le θ hθ n w t)
    simpa only [Real.sqrt_mul hC,Real.sqrt_sq_eq_abs,abs_norm] using h
  have hs := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) => hw w)
  have hsum : (∑ w : Fin n → Fin 4, ‖A.canonicalGraphWordPath θ hθ n w t‖) ≤
      (4 : ℝ)^n*(Real.sqrt (2/P+2*P)*‖A.realization (n+1) t‖) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hs
  have h := physicalTensorLp_norm_le P k m (A.pointField t) (A.pointField_smooth t) n
    (fun w => A.canonicalGraphWordPath θ hθ n w t)
    (fun w => A.canonicalGraphWordPath_ae θ hθ n w t)
  exact (h.trans (mul_le_mul_of_nonneg_left hsum
    (pow_nonneg (frequencyFactor_nonneg k m) n))).trans_eq (by ring)

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit


