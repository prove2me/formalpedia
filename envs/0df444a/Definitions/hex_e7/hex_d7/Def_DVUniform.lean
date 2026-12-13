-- Prove2me | Definitions.hex_e7.hex_d7.Def_DVUniform
-- name    : DVUniform
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:14:56.031084+00:00
-- url     : https://prove2.me/theorems/e7d7e1b5-f9f9-5dd1-aef8-7f798917e2d9
-- title:
--   Uniform output estimates for a common choice of forms
-- statement:
--   A purified output and its spectral data define a scalar witness on a complex strip. The boundary estimates control its interior value. A single choice of alternating forms then satisfies the entropy and moment requirements used for all word lengths.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.FlattenMask, Delayed.Proof.MaskWeights, Delayed.Proof.PurifiedOutput, Delayed.Proof.MaskAmplitude.

import Definitions.hex_d4.hex_10.Def_DVContact
import Definitions.hex_0d.hex_e2.Def_DVMask
import Definitions.hex_c9.hex_13.Def_DVMoments
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

section

/- Delayed.Proof.FlattenMask -/
/-!
# Flattening a word of split mask channels

The same coordinate bijection flattens the reported flags, the noise
labels and the Kraus samples. The equality holds on all input states.
Only projective multiplication is required of the displacements.
-/

noncomputable section
namespace Delayed.Proof

open Finset Nonadditivity Nonadditivity.DeterministicCatalogue Nonadditivity.FreeBridge
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped Matrix

variable {ζ d : Type} [Fintype d] [DecidableEq d] {p m n : ℕ} [Fact p.Prime]
  (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
  (F : ζ → (Fin m → ZMod p) → unitary (Matrix d d ℂ))
  (z : Fin n → ζ)

/-- The projective representation in the full tuple basis. -/
def flatMaskUnitary (v : Fin (n*m) → ZMod p) : unitary (Matrix (Fin n → d) (Fin n → d) ℂ) :=
  ⟨Moment.blockTensor (fun j => (F (z j) (flagBlocks _ n m v j)).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, tensor_adjoint, BlockWeyl.tensor_mul]
    simpa only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self] using!
      (tensor_one (n := n) (d := d))⟩

theorem flatMaskUnitary_mul (hF : ∀ r u v, ∃ c : ℂ, Complex.normSq c = 1 ∧
    (F r u).val * (F r v).val = c • (F r (u+v)).val) (u v : Fin (n*m) → ZMod p) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧
      (flatMaskUnitary F z u).val * (flatMaskUnitary F z v).val = c • (flatMaskUnitary F z (u+v)).val := by
  choose c hc he using fun j =>
    hF (z j) (flagBlocks _ n m u j) (flagBlocks _ n m v j)
  refine ⟨∏ j, c j, by simp [map_prod, hc], ?_⟩
  change Moment.blockTensor _ * Moment.blockTensor _ = _
  rw [BlockWeyl.tensor_mul]
  simp_rw [he]
  rw [tensor_scaled]
  rfl

local notation "Tag" => Fin (a*p) ⊕ Fin (b*q)
local notation "Sample" => Fin (a*p) ⊕ (Fin (b*q) × ZMod p)

private theorem flatMask_kraus (k : Fin (n*m) → Sample) (f : Fin (n*m) → Tag)
    (x y : Fin n → d) :
    (splitMask p a b q ha hq (flatMaskUnitary F z)).kraus k (f,x) y =
    ∏ j, (splitMask p a b q ha hq (F (z j))).kraus (flagBlocks _ n m k j)
      (flagBlocks _ n m f j, x j) (y j) := by
  let E := flagBlocks Sample n m
  let G := flagBlocks Tag n m
  let w j := ∏ i, maskWeight p a b q (E k j i)
  have hw (j) : 0 ≤ w j := prod_nonneg fun i _ => maskWeight_nonneg p a b q _
  have mass : (∏ i, maskWeight p a b q (k i)) = ∏ j, w j := by
    rw [← finProdFinEquiv.prod_comp (fun i => maskWeight p a b q (k i)), Fintype.prod_prod_type]
    rfl
  have reports : (∀ j, maskReport p a b q ∘ E k j = G f j) ↔ maskReport p a b q ∘ k = f :=
    ⟨fun h => G.injective (funext h), fun h j => congrFun (congrArg G h) j⟩
  simp only [splitMask, Flagged.independentChannel, TensorFlags.flagged_kraus]
  change (if maskReport p a b q ∘ k = f then
      (Real.sqrt (∏ i, maskWeight p a b q (k i)) : ℂ) *
        (∏ j, (F (z j) (maskNoise p a b q ∘ E k j)).val (x j) (y j)) else 0) =
    ∏ j, if maskReport p a b q ∘ E k j = G f j then
      (Real.sqrt (w j) : ℂ) * (F (z j) (maskNoise p a b q ∘ E k j)).val (x j) (y j) else 0
  rw [mass, Real.sqrt_prod _ (fun j _ => hw j), Complex.ofReal_prod,
    Fintype.prod_ite_zero, prod_mul_distrib]
  simp only [reports]

/-- Replace a heterogeneous word by a single channel on all coordinates
with the same data and reported flags, up to basis relabeling. -/
theorem flatten_mask (F : ζ → (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hF : ∀ r u v, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (F r u).val * (F r v).val = c • (F r (u+v)).val) (z : Fin n → ζ) :
    ∃ U : (Fin (n*m) → ZMod p) → unitary (Matrix (Fin n → d) (Fin n → d) ℂ),
      (∀ u v, ∃ c : ℂ, Complex.normSq c = 1 ∧ (U u).val * (U v).val = c • (U (u+v)).val) ∧
      ∃ (Ei : TensorChainIndex d n ≃ (Fin n → d))
        (Eo : TensorChainIndex ((Fin m → Tag) × d) n ≃ ((Fin (n*m) → Tag) × (Fin n → d))),
        ∀ ρ : DensityMatrix (TensorChainIndex d n),
          (splitMask p a b q ha hq U).output (ρ.reindex Ei) =
            ((wordChannel (fun r => splitMask p a b q ha hq (F r)) n z).output ρ).reindex Eo := by
  let T := fun r => splitMask p a b q ha hq (F r)
  let W := wordChannel T n z
  let D := splitMask p a b q ha hq (flatMaskUnitary F z)
  let Ei := chainTupleEquiv d n
  let Eo := (chainTupleEquiv ((Fin m → Tag) × d) n).trans
    ((wordFlagEquiv (Fin m → Tag) d n).symm.trans
      ((flagBlocks Tag n m).symm.prodCongr (Equiv.refl (Fin n → d))))
  let Ek := (chainTupleEquiv (Fin m → Sample) n).trans (flagBlocks Sample n m).symm
  refine ⟨flatMaskUnitary F z, flatMaskUnitary_mul F z hF, Ei, Eo, ?_⟩
  have hk (k) : D.kraus k = (W.reindex Ei Eo).kraus (Ek.symm k) := by
    ext ⟨f, x⟩ y : 1
    change D.kraus k (f, x) y =
      (wordTuple T n z).kraus (flagBlocks _ n m k) (wordFlag (flagBlocks _ n m f) x) y
    rw [wordTuple_kraus]
    exact flatMask_kraus a b q ha hq F z k f x y
  intro ρ
  apply DensityMatrix.ext
  rw [output_matrix, map_eq_of_kraus_equiv (W.reindex Ei Eo) D Ek hk]
  exact W.reindex_map Ei Eo ρ.matrix

end Delayed.Proof

end
end

section

/- Delayed.Proof.MaskWeights -/
/-!
# The unit vector of split-mask amplitudes

Each hidden sample determines one public flag. Summing first over
flags removes the extra factor of the public alphabet in the norm bound.
-/

namespace Delayed.Proof

variable (p a b q : ℕ) [Fact p.Prime]

noncomputable def maskRoot
    (x : (Fin (a*p) ⊕ Fin (b*q)) × (Fin (a*p) ⊕ (Fin (b*q) × ZMod p))) : ℝ :=
  if x.1 = maskReport p a b q x.2 then Real.sqrt (maskWeight p a b q x.2) else 0

theorem maskRoot_nonneg
    (x : (Fin (a*p) ⊕ Fin (b*q)) × (Fin (a*p) ⊕ (Fin (b*q) × ZMod p))) :
    0 ≤ maskRoot p a b q x := by
  unfold maskRoot
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem maskRoot_unit (ha : 0 < a) (hq : 0 < q) :
    ∑ x, maskRoot p a b q x ^ 2 = 1 := by
  rw [Fintype.sum_prod_type_right, ← maskWeight_sum p a b q ha hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [maskRoot, ite_pow, Real.sq_sqrt (maskWeight_nonneg p a b q k)]

theorem maskRoot_budget (ha : 0 < a) (hq : 0 < q) :
    (∑ x, maskRoot p a b q x)^2 ≤ ((a*p+b*q*p : ℕ) : ℝ) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
    (fun k => Real.sqrt (maskWeight p a b q k))
  have hs (k) : Real.sqrt (maskWeight p a b q k) ^ 2 = maskWeight p a b q k :=
    Real.sq_sqrt (maskWeight_nonneg p a b q k)
  rw [Fintype.sum_prod_type_right]
  simpa [maskRoot, hs, maskWeight_sum p a b q ha hq, ZMod.card] using! cs

theorem maskRoot_prod {I : Type} [Fintype I]
    (f : I → Fin (a*p) ⊕ Fin (b*q)) (k : I → Fin (a*p) ⊕ (Fin (b*q) × ZMod p)) :
    (∏ i, (maskRoot p a b q (f i, k i) : ℂ)) =
      if f = maskReport p a b q ∘ k then
        ∏ i, (Real.sqrt (maskWeight p a b q (k i)) : ℂ) else 0 := by
  simp only [maskRoot, apply_ite Complex.ofReal, Complex.ofReal_zero, Fintype.prod_ite_zero]
  apply ite_congr
  · simp only [funext_iff, Function.comp_apply]
  · exact fun _ => rfl
  · exact fun _ => rfl

end Delayed.Proof

end

section

/- Delayed.Proof.PurifiedOutput -/
/-!
# Purified channel outputs

Stack the blocks `T.kraus k * A` horizontally. The resulting matrix has
left Gram matrix `T.map (A * Aᴴ)`. Thus the normalized Gram matrices of
these amplitudes are exactly the channel outputs.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Delayed.Proof

variable {d o κ : Type} [Fintype d] [DecidableEq d] [Fintype o] [Fintype κ]

noncomputable def channelAmplitude (T : KrausChannel d o κ) (A : Matrix d d ℂ) :
    Matrix o (κ × d) ℂ :=
  Matrix.of (fun i j => (T.kraus j.1 * A) i j.2)

theorem channelAmplitude_apply (T : KrausChannel d o κ) (A : Matrix d d ℂ)
    (i : o) (k : κ) (y : d) : channelAmplitude T A i (k,y) = (T.kraus k * A) i y := rfl

theorem channelAmplitude_smul (T : KrausChannel d o κ) (c : ℂ) (A : Matrix d d ℂ) :
    channelAmplitude T (c • A) = c • channelAmplitude T A := by
  ext i ⟨k,y⟩
  rw [Matrix.smul_apply, channelAmplitude_apply, channelAmplitude_apply, Matrix.mul_smul]
  rfl

theorem channelAmplitude_add (T : KrausChannel d o κ) (A B : Matrix d d ℂ) :
    channelAmplitude T (A + B) = channelAmplitude T A + channelAmplitude T B := by
  ext i ⟨k,y⟩
  simp only [Matrix.add_apply, channelAmplitude_apply, Matrix.mul_add]

noncomputable def channelAmplitudeLinear (T : KrausChannel d o κ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix o (κ × d) ℂ where
  toFun := channelAmplitude T
  map_add' := channelAmplitude_add T
  map_smul' := channelAmplitude_smul T

theorem channelAmplitude_map (T : KrausChannel d o κ) (A : Matrix d d ℂ) :
    channelAmplitude T A * (channelAmplitude T A)ᴴ = T.map (A * Aᴴ) := by
  calc
    _ = ∑ k, (T.kraus k * A) * (T.kraus k * A)ᴴ := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_apply]
      rfl
    _ = _ := by
      simp only [KrausChannel.map, Matrix.conjTranspose_mul, Matrix.mul_assoc]

variable [DecidableEq o]

theorem exists_channelAmplitude [Nonempty d] (T : KrausChannel d o κ) (ρ : DensityMatrix d) :
    ∃ A, channelAmplitude T A * (channelAmplitude T A)ᴴ = (T.output ρ).matrix := by
  have herm : (CFC.sqrt ρ.matrix)ᴴ = CFC.sqrt ρ.matrix :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  refine ⟨CFC.sqrt ρ.matrix, ?_⟩
  rw [channelAmplitude_map, herm, CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg,
    KrausChannel.output_matrix]

theorem output_of_channelAmplitude (T : KrausChannel d o κ) (A : Matrix d d ℂ)
    (h : (channelAmplitude T A * (channelAmplitude T A)ᴴ).trace = 1) :
    ∃ ρ : DensityMatrix d, channelAmplitude T A * (channelAmplitude T A)ᴴ = (T.output ρ).matrix := by
  rw [channelAmplitude_map, KrausChannel.trace_map] at h
  exact ⟨⟨A * Aᴴ, Matrix.posSemidef_self_mul_conjTranspose A, h⟩, channelAmplitude_map T A⟩

theorem splitMask_amplitude {m : ℕ} (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (A : Matrix d d ℂ)
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) (x : d)
    (k : Fin m → Fin (a*p) ⊕ (Fin (b*q) × ZMod p)) (y : d) :
    channelAmplitude (splitMask p a b q ha hq U) A (f,x) (k,y) =
      if f = maskReport p a b q ∘ k then
        (∏ i, (Real.sqrt (maskWeight p a b q (k i)) : ℂ)) *
          ((U (maskNoise p a b q ∘ k) : Matrix d d ℂ) * A) x y else 0 := by
  have sel (t : Fin m → Fin (a*p) ⊕ Fin (b*q)) (M : Matrix d d ℂ) :
      ((selector (ι := d) t)ᴴ * M) (f,x) y = if f = t then M x y else 0 := by
    by_cases h : f = t <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, selector, h]
  simp only [channelAmplitude_apply, splitMask, Flagged.independentChannel, Flagged.channel,
    Flagged.attach, KrausChannel.randomUnitary, Matrix.mul_assoc, Matrix.smul_mul, sel,
    Matrix.smul_apply, smul_eq_mul]
  rw [Real.sqrt_prod _ (fun i _ => maskWeight_nonneg p a b q (k i)), Complex.ofReal_prod]

end Delayed.Proof

end

section

/- Delayed.Proof.MaskAmplitude -/
/-!
# Product amplitudes of the split mask

Removing the unitary controlled by the noise word leaves the input
matrix multiplied by one scalar amplitude per site.
-/

namespace Delayed.Proof

variable {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}
  (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q)
  (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (A : Matrix d d ℂ)

theorem maskAmplitude_twist :
    channelAmplitude (splitMask p a b q ha hq U) A =
      twist (fun k => U (maskNoise p a b q ∘ k))
        (fun x => (∏ j, (maskRoot p a b q (x j) : ℂ)) • A) := by
  ext ⟨f,r⟩ ⟨k,t⟩ : 1
  rw [splitMask_amplitude]
  simp only [twist, Matrix.of_apply, maskRoot_prod, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, ite_mul, zero_mul]

theorem maskAmplitude_entry
    (x : Fin m → (Fin (a*p) ⊕ Fin (b*q)) × (Fin (a*p) ⊕ (Fin (b*q) × ZMod p))) (r t : d) :
    untwist (fun k => U (maskNoise p a b q ∘ k))
      (channelAmplitude (splitMask p a b q ha hq U) A) x r t =
        (∏ j, (maskRoot p a b q (x j) : ℂ)) * A r t := by
  rw [maskAmplitude_twist, untwist_twist]
  rfl

end Delayed.Proof

end

section

/- Delayed.Proof.MaskFlagsEntropy -/
/-!
# Shannon entropy of the split mask flags

Every retained site contributes an extra `log (p/q)` to the negative
log probability. Averaging over the reported labels therefore requires
only the mean number of retained sites.
-/

noncomputable section
namespace Delayed.Proof

open Finset Nonadditivity

variable (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q)

private def keptCount {m : ℕ} (t : Fin m → Bool) : ℝ :=
  ∑ i, if t i then (1:ℝ) else 0

private theorem mean_keptCount (m : ℕ) (l : ℝ) :
    MaskDerivative.mean (keptCount (m := m)) l = (m:ℝ) * l := by
  have site (i : Fin m) :
      (∑ t : Fin m → Bool, (∏ j, MaskDerivative.bit l (t j)) * (if t i then (1:ℝ) else 0)) = l := by
    simpa only [MaskDerivative.bit, mem_singleton, forall_eq, card_singleton, pow_one] using!
      Tilt.supportSurvival l ({i} : Finset (Fin m))
  simp only [MaskDerivative.mean, keptCount, mul_sum]
  rw [sum_comm]
  simp_rw [site]
  simp

include ha hq

private theorem maskFlag_neg_log {m : ℕ} (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) :
    -Real.log (maskFlagMass p a b q f) =
      m * Real.log (((a:ℝ)+b)*q) + keptCount (Sum.isLeft ∘ f) * Real.log ((p:ℝ)/q) := by
  have hp := (Fact.out : p.Prime).pos
  have site (t : Bool) : Real.log (if t then (q:ℝ)/p else 1) =
      -((if t then (1:ℝ) else 0) * Real.log ((p:ℝ)/q)) := by
    cases t
    · simp
    · simp only [if_true, one_mul]
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
      ring
  have h (i : Fin m) (_ : i ∈ univ) : (if (f i).isLeft then (q:ℝ)/p else 1) ≠ 0 := by
    split <;> positivity
  rw [maskFlagMass_eq p a b q ha hq, Real.log_mul (by positivity) (prod_ne_zero_iff.mpr h),
    Real.log_inv, Real.log_pow, Real.log_prod h]
  simp_rw [site]
  rw [sum_neg_distrib, ← sum_mul]
  simp only [keptCount, Function.comp_apply, neg_add, neg_neg]

/-- Shannon entropy in nats, using the same logarithm as the mask deficit. -/
theorem maskFlag_entropy {l : ℝ} (hl : l = (a:ℝ)/(a+(b:ℝ))) (m : ℕ) :
    Entropy.shannon (maskFlagMass p a b q (m := m)) =
      m * (Real.log (((a:ℝ)+b)*q) + l * Real.log ((p:ℝ)/q)) := by
  unfold Entropy.shannon
  rw [← sum_neg_distrib]
  simp_rw [← mul_neg, maskFlag_neg_log p a b q ha hq, mul_add, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, maskFlagMass_sum p a b q ha hq,
    one_mul, maskFlag_mean p a b q ha hq hl, mean_keptCount]

end Delayed.Proof

end
end

section

/- Delayed.Proof.MaskEntropy -/
/-!
# Entropy of the reported mask word

The varying sublabel multiplicity enters only through the Shannon
entropy of the flags. The mean deficit uses the original Bernoulli law.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.PhysicalSprinkling
open Nonadditivity.DeterministicCatalogue Finset

namespace Delayed.Proof

variable {p m n : ℕ} [Fact p.Prime] {d ζ : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
local notation "Tag" => Fin (a*p) ⊕ Fin (b*q)

theorem mask_entropy {l : ℝ} (hl : l = (a:ℝ)/(a+(b:ℝ)))
    (S : ζ → System p m d) (z : Fin n → ζ) (ρ : DensityMatrix (Fin n → d)) :
    let T := fun r => splitMask p a b q ha hq (S r).U
    let P := productSystem (fun j => S (z j))
    ((wordTuple T n z).output ρ).vonNeumann =
      ((n*m:ℕ):ℝ) * (Real.log (((a:ℝ)+b)*q) + l*Real.log ((p:ℝ)/q)) +
      Real.log (Fintype.card (Fin n → d)) - MaskDerivative.mean (deficit P ρ) l := by
  intro T P
  let E := ((flagBlocks Tag n m).prodCongr (Equiv.refl (Fin n → d))).trans
    (wordFlagEquiv (Fin m → Tag) d n)
  let σ := (wordTuple T n z).output ρ
  let s := fun f : Fin (n*m) → Tag => state P ρ (Sum.isLeft ∘ f)
  let w := maskFlagMass p a b q (m := n*m)
  have hsum : ∑ f, w f = 1 := maskFlagMass_sum p a b q ha hq _
  have hdiag (f : Fin (n*m) → Tag) (x y : Fin n → d) :
      (σ.reindex E.symm).matrix (f,x) (f,y) = (w f : ℂ) * (s f).matrix x y :=
    congrArg (fun M : Matrix (Fin n → d) (Fin n → d) ℂ => M x y)
      (mask_coordinates a b q ha hq S z ρ f)
  have hsp : ∀ r k, ∃ c, ∀ t, t ≠ c → ∀ x y, (T r).kraus k (t,x) y = 0 := by
    intro r k
    unfold T splitMask Flagged.independentChannel Flagged.channel
    exact attach_sparse _ _ k
  have hoff (f g : Fin (n*m) → Tag) (ne : f ≠ g) (x y : Fin n → d) :
      (σ.reindex E.symm).matrix (f,x) (g,y) = 0 :=
    flag_off (wordTuple T n z) wordFlag (word_sparse T hsp n z) ρ _ _
      (fun h => ne ((flagBlocks Tag n m).injective h)) x y
  have h := FlagEntropy.entropy_of_flags w (fun f => (maskFlagMass_pos p a b q ha hq f).le)
    hsum s (σ.reindex E.symm) hdiag hoff
  rw [DensityMatrix.reindex_entropy, show shannon w = _ from maskFlag_entropy p a b q ha hq hl _] at h
  rw [h, ← maskFlag_mean p a b q ha hq hl]
  simp only [deficit, mul_sub, sum_sub_distrib, ← sum_mul, maskFlagMass_sum p a b q ha hq, one_mul]
  dsimp only [s, w]
  ring

end Delayed.Proof

end

section

/- Delayed.Proof.MaskRate -/
/-!
# The order-one mask margin in bits

The log likelihood from the flags cancels the corresponding term
in the data deficit. Half the shortfall pays for the moment error.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.DeterministicCatalogue Nonadditivity.Entropy
namespace Delayed.Proof

theorem mask_rate {o : Type} [Fintype o] [DecidableEq o] {p m n e a b q : ℕ} [Fact p.Prime]
    (big : 336 ≤ Real.log (p:ℝ)) (hm : Even m) (pos : 0 < m) (he : e ≤ m / p)
    (Q : QualitativeParameters.Bounds p) (hq : (q:ℝ) = Q.root) (σ : DensityMatrix o)
    (D : ℝ) (hσ : σ.vonNeumann =
      ((n*m:ℕ):ℝ) * (Real.log (((a:ℝ)+b)*q) + Q.l*Real.log ((p:ℝ)/q)) +
      Real.log (Fintype.card (Fin n → Fin (p^(m/2)))) - D)
    (hd : D ≤ ((n*m:ℕ):ℝ) * (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 +
      (e:ℝ)*Real.log 2/m - Real.log 2*sharpShortfall p)) :
    n * (m * maskTarget p a b q (Scalar.log2 (1+Q.k*Q.u^2)/2) + (m:ℝ)/p) ≤
      renyiBits 1 σ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have logpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have half : ((m/2 : ℕ):ℝ) = (m:ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.mp hm)
  have budget : (e:ℝ)/m ≤ 1/(p:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp he
  have margin : (e:ℝ)*Real.log 2/m - Real.log 2*sharpShortfall p ≤ -Real.log 2/p := by
    have h := mul_le_mul_of_nonneg_left (wide_double_shortfall big) logpos.le
    have hb := mul_le_mul_of_nonneg_left budget logpos.le
    simp only [div_eq_mul_inv] at h hb ⊢
    linarith only [h,hb]
  rw [renyiBits_one, le_div_iff₀ logpos, hσ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, half,
    Nat.cast_mul, show Real.log ((p:ℝ)/q) = Q.theta by rw [hq, Q.theta_eq]]
  rw [Nat.cast_mul] at hd
  unfold maskTarget Scalar.log2
  rw [Nat.cast_mul, Nat.cast_add]
  have h := mul_le_mul_of_nonneg_left margin (by positivity : 0 ≤ (n:ℝ)*m)
  rw [mul_assoc, add_mul, mul_assoc, add_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ logpos.ne',
    div_mul_cancel₀ _ logpos.ne', div_mul_eq_mul_div, div_mul_cancel₀ _ logpos.ne']
  simp only [div_eq_mul_inv] at h hd ⊢
  linarith only [hd,h]

end Delayed.Proof

end

section

/- Delayed.Proof.SpectralRows -/
/-!
# Rectangular factors in the output eigenbasis

For a matrix with left Gram matrix ρ, divide each eigenbasis row by
the square root of its weight. Zero-weight rows vanish and stay zero.
The resulting rows have Gram matrix equal to the support projection.
-/

open Nonadditivity.Entropy
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Delayed.Proof

variable {d e : Type} [Fintype d] [DecidableEq d] [Fintype e]

private theorem normalize_rows (ρ : DensityMatrix d) (Z : Matrix d e ℂ)
    (h : Z * Zᴴ = Matrix.diagonal (fun i => (ρ.weights i : ℂ))) :
    ∃ V : Matrix d e ℂ,
      V * Vᴴ = Matrix.diagonal (fun i => if ρ.weights i = 0 then (0 : ℂ) else 1) ∧
      Z = Matrix.diagonal (fun i => (Real.sqrt (ρ.weights i) : ℂ)) * V := by
  let a (i : d) : ℂ := Real.sqrt (ρ.weights i)
  let D := Matrix.diagonal (fun i => (a i)⁻¹)
  have hD : Dᴴ = D := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [a]
  have sq (i : d) : a i * a i = (ρ.weights i : ℂ) := by
    dsimp only [a]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.weights_nonneg i)]
  have nz (i : d) (hi : ρ.weights i ≠ 0) : a i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (ρ.weights_nonneg i) hi.symm)).ne'
  refine ⟨D * Z, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hD, ← Matrix.mul_assoc, Matrix.mul_assoc D Z, h,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : ρ.weights i = 0
    · simp [hi]
    · rw [if_neg hi, ← sq, ← mul_assoc, inv_mul_cancel₀ (nz i hi), one_mul, mul_inv_cancel₀ (nz i hi)]
  · have hs : (Matrix.diagonal a * D - 1) * (Z * Zᴴ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, h,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : ρ.weights i = 0
      · simp [hi]
      · rw [mul_inv_cancel₀ (nz i hi), one_mul]
    have hz := (Matrix.mul_self_mul_conjTranspose_eq_zero Z _).mp hs
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hz
    exact hz.symm

/-- The decomposition needs no relative dimension assumption on the two registers. -/
theorem spectral_rows (ρ : DensityMatrix d) (Y : Matrix d e ℂ) (h : Y * Yᴴ = ρ.matrix) :
    ∃ U : Matrix d d ℂ, ∃ V : Matrix d e ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      V * Vᴴ = Matrix.diagonal (fun i => if ρ.weights i = 0 then (0 : ℂ) else 1) ∧
      Y = U * Matrix.diagonal (fun i => (Real.sqrt (ρ.weights i) : ℂ)) * V := by
  let U : Matrix d d ℂ := ρ.positive.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self ρ.positive.isHermitian.eigenvectorUnitary
  have hu' : U * Uᴴ = 1 := Unitary.coe_mul_star_self ρ.positive.isHermitian.eigenvectorUnitary
  have hz : (Uᴴ * Y) * (Uᴴ * Y)ᴴ = Matrix.diagonal (fun i => (ρ.weights i : ℂ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ Y, h]
    have hd := ρ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    exact hd
  obtain ⟨V, hv, eq⟩ := normalize_rows ρ (Uᴴ * Y) hz
  refine ⟨U, V, hu, hu', hv, ?_⟩
  rw [Matrix.mul_assoc, ← eq, ← Matrix.mul_assoc, hu', Matrix.one_mul]

theorem spectral_unitary_norm (U : Matrix d d ℂ) (hu : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, one_pow, ← Matrix.l2_opNorm_conjTranspose_mul_self, hu, ← Matrix.diagonal_one,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => le_of_eq (norm_one : ‖(1 : ℂ)‖ = 1)

theorem spectral_rows_norm [DecidableEq e] (ρ : DensityMatrix d) (V : Matrix d e ℂ)
    (hv : V * Vᴴ = Matrix.diagonal (fun i => if ρ.weights i = 0 then (0 : ℂ) else 1)) :
    ‖V‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq, one_pow, ← Matrix.l2_opNorm_conjTranspose V, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_conjTranspose, hv, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split <;> simp

/-- A bilinear pairing, with no conjugation of the diagonal coefficients. -/
theorem spectral_rows_trace (ρ : DensityMatrix d) (U : Matrix d d ℂ) (V : Matrix d e ℂ)
    (hu : Uᴴ * U = 1)
    (hv : V * Vᴴ = Matrix.diagonal (fun i => if ρ.weights i = 0 then (0 : ℂ) else 1))
    (f g : d → ℂ) (hf : ∀ i, ρ.weights i = 0 → f i = 0) :
    ((U * Matrix.diagonal f * V) * (Vᴴ * Matrix.diagonal g * Uᴴ)).trace = ∑ i, f i * g i := by
  rw [← Matrix.mul_assoc _ _ Uᴴ, Matrix.trace_mul_comm _ Uᴴ]
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [Matrix.mul_assoc (Matrix.diagonal f) V, hv, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ρ.weights i = 0
  · simp [hi, hf i hi]
  · simp [hi]

end Delayed.Proof

end

section

/- Delayed.Proof.StripEntropy -/
/-!
# Entropy loss from the strip estimate

The logarithms of the two factors have opposite entropy coefficients.
After cancellation the order below one can be replaced by the von
Neumann entropy, including for singular input states.
-/

open Nonadditivity Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {o : Type} [Fintype o] [DecidableEq o]

private theorem strip_log_power (ρ : DensityMatrix o) {a : ℝ≥0} (ha : 0 < a) (hne : a ≠ 1) :
    Real.log (∑ i, ρ.weights i ^ (a:ℝ)) = (1 - (a:ℝ)) * renyiBits a ρ * Real.log 2 := by
  have he : (1:ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  simp only [renyiBits, if_neg ha.ne', if_neg hne, Scalar.log2]
  rw [mul_div_cancel₀ _ he, div_mul_cancel₀ _ Scalar.log_two_pos.ne']

theorem strip_entropy (ρ σ : DensityMatrix o) (s : ℕ) {ξ K : ℝ} {β : ℝ≥0}
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hβ : 1 < β) (hb : (β:ℝ) = 1 / (1-ξ))
    (h : (∑ i, ρ.weights i ^ (β:ℝ)) ^ ((1-ξ)/2) * (∑ i, σ.weights i ^ (1-ξ/2)) ≤
      Real.exp (s * ξ^2 * K)) :
    renyiBits 1 σ - 2 * s * ξ * K / Real.log 2 ≤ renyiBits β ρ := by
  let α : ℝ≥0 := ⟨1 - ξ/2, by linarith⟩
  have hα : 0 < α := NNReal.coe_pos.mp (show 0 < 1 - ξ/2 by linarith)
  have hα' : α < 1 := NNReal.coe_lt_one.mp (show 1 - ξ/2 < 1 by linarith)
  have hρ := state_power_sum_pos ρ (β:ℝ)
  have hσ := state_power_sum_pos σ (α:ℝ)
  have hl := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hρ ((1-ξ)/2)) hσ) h
  have coeff : (1-ξ)/2 * (1-(β:ℝ)) = -ξ/2 := by
    rw [hb]
    field_simp [(sub_pos.mpr hξ').ne']
    ring
  rw [Real.log_mul (Real.rpow_pos_of_pos hρ _).ne' hσ.ne', Real.log_rpow hρ, Real.log_exp,
    strip_log_power ρ (zero_lt_one.trans hβ) hβ.ne', strip_log_power σ hα hα'.ne,
    ← mul_assoc, ← mul_assoc, coeff, show 1 - (α:ℝ) = ξ/2 from sub_sub_cancel 1 (ξ/2)] at hl
  apply (sub_le_sub_right (renyiBits_ge_one_order σ hα'.le) _).trans
  rw [sub_le_comm, le_div_iff₀ Scalar.log_two_pos]
  apply le_of_mul_le_mul_left _ hξ
  linarith only [hl]

end Delayed.Proof

end

section

/- Delayed.Proof.StripSpectra -/
/-!
# Analytic matrix tests in the output eigenbasis

The first test uses normalized powers of the output weights. The second
uses the original weights and reverses the strip parameter. Keeping the
adjoints on the constant factors makes both tests analytic.
-/

open Nonadditivity.Entropy Complex.HadamardThreeLines
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace Delayed.Proof

variable {d e : Type} [Fintype d]

private theorem mass_le_one (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (i : d) : p i ≤ 1 :=
  (Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)).trans_eq hs

private theorem left_power (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (z : ℂ) (hz : z.re = 0) :
    ∑ i, stripPower (p i) z * star (stripPower (p i) z) = 1 := by
  have h (i : d) : ‖stripPower (p i) z‖ ^ 2 = p i := by
    rw [stripPower_norm (hp i) hz.ge, hz, add_zero, ← Real.sqrt_eq_rpow, Real.sq_sqrt (hp i)]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h,
    ← Complex.ofReal_sum, hs, Complex.ofReal_one]

variable [DecidableEq d]

private theorem power_flow (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (θ : ℂ → ℂ) (hd : Differentiable ℂ θ) (hθ : ∀ z ∈ verticalClosedStrip 0 1, -1 ≤ (θ z).re) :
    StripFlow (fun z => Matrix.diagonal (fun i => stripPower (p i) (θ z))) := by
  refine stripFlow_diagonal _ fun i => stripScalar_of_differentiable
    ((stripPower_differentiable (p i)).comp hd) ?_
  exact fun z hz => stripPower_norm_le_one (hp i) (mass_le_one p hp hs i) (hθ z hz)

private theorem diagonal_entry_le (R : Matrix d d ℂ) (i : d) : ‖R i i‖ ≤ ‖R‖ := by
  let x : EuclideanSpace ℂ d := PiLp.single 2 i (1 : ℂ)
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv d ℂ).symm (R *ᵥ x)) i).trans
    (Matrix.l2_opNorm_mulVec R x)
  change ‖(R *ᵥ Pi.single i 1) i‖ ≤ ‖R‖ * ‖x‖ at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, x, PiLp.norm_single, norm_one, mul_one]
    using h

private theorem diagonal_pair_le (f : d → ℂ) (hf : ∑ i, ‖f i‖ = 1) (R : Matrix d d ℂ) :
    ‖(Matrix.diagonal f * R).trace‖ ≤ ‖R‖ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖f i‖ * ‖R‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (diagonal_entry_le R i) (norm_nonneg _)
    _ = ‖R‖ := by rw [← Finset.sum_mul, hf, one_mul]

variable [Fintype e] [DecidableEq e]

private theorem right_pair (U : Matrix d d ℂ) (V : Matrix d e ℂ)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (f : d → ℂ) (hf : ∑ i, ‖f i‖ = 1)
    (D : Matrix e d ℂ) : ‖(U * Matrix.diagonal f * V * D).trace‖ ≤ ‖D‖ := by
  rw [Matrix.mul_assoc _ V, Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc]
  refine (diagonal_pair_le f hf _).trans ?_
  calc
    ‖V * D * U‖ ≤ ‖V * D‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖V * D‖ := mul_le_of_le_one_right (norm_nonneg _) hu
    _ ≤ ‖V‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖D‖ := mul_le_of_le_one_left (norm_nonneg _) hv

private theorem right_dual (U : Matrix d d ℂ) (V : Matrix d e ℂ)
    (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (g : d → ℂ) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖Vᴴ * Matrix.diagonal g * Uᴴ‖ ≤ 1 := by
  have hd : ‖Matrix.diagonal g‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hg
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) ?_)
  · refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) hd)
    rwa [Matrix.l2_opNorm_conjTranspose]
  · rwa [Matrix.l2_opNorm_conjTranspose]

variable (ρ : DensityMatrix d) (Y : Matrix d e ℂ) (h : Y * Yᴴ = ρ.matrix) {ξ : ℝ}

include h in
theorem strip_positive_test {β : ℝ≥0} (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hβ : (β : ℝ) = 1 / (1 - ξ)) :
    ∃ X : ℂ → Matrix d e ℂ, StripFlow X ∧
      (∀ z : ℂ, z.re = 0 → (X z * (X z)ᴴ).trace = 1) ∧
      (∀ z : ℂ, z.re = 1 → ∀ D : Matrix e d ℂ, ‖(X z * D).trace‖ ≤ ‖D‖) ∧
      (X ξ * Yᴴ).trace = (((∑ i, ρ.weights i ^ (β : ℝ)) ^ ((1 - ξ) / 2) : ℝ) : ℂ) := by
  obtain ⟨U, V, hu, _, hv, hy⟩ := spectral_rows ρ Y h
  let p (i : d) := ρ.weights i ^ (β : ℝ) / ∑ k, ρ.weights k ^ (β : ℝ)
  let f (z : ℂ) (i : d) := stripPower (p i) z
  have law : (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 :=
    stripPower_law ρ.weights ρ.weights_nonneg ρ.weights_sum β
  have hf (z : ℂ) (i : d) (hi : ρ.weights i = 0) : f z i = 0 := by
    have hb : 0 < (β : ℝ) := hβ.symm ▸ one_div_pos.mpr (sub_pos.mpr hξ')
    simp [f, p, hi, Real.zero_rpow hb.ne', stripPower]
  refine ⟨fun z => U * Matrix.diagonal (f z) * V, ?_, ?_, ?_, ?_⟩
  · have hp := power_flow p law.1 law.2 id differentiable_id
      (fun _ hz => (neg_nonpos.mpr zero_le_one).trans hz.1)
    exact stripFlow_mul (stripFlow_mul (stripFlow_const U) hp) (stripFlow_const V)
  · intro z hz
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      ← Matrix.mul_assoc Vᴴ, spectral_rows_trace ρ U V hu hv _ _ (hf z)]
    exact left_power p law.1 law.2 z hz
  · intro z hz D
    apply right_pair U V (spectral_unitary_norm U hu) (spectral_rows_norm ρ V hv) (f z) _ D
    refine (Finset.sum_congr rfl fun i _ => ?_).trans law.2
    rw [show f z i = stripPower (p i) z from rfl, stripPower_norm (law.1 i)
      (show 0 ≤ z.re by rw [hz]; exact zero_le_one), hz]
    norm_num
  · have hreal : star (fun i => (Real.sqrt (ρ.weights i) : ℂ)) =
        (fun i => (Real.sqrt (ρ.weights i) : ℂ)) := by
      funext i
      simp
    rw [hy, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      hreal, ← Matrix.mul_assoc Vᴴ, spectral_rows_trace ρ U V hu hv _ _ (hf ξ)]
    exact stripPower_positive_sum ρ.weights ρ.weights_nonneg ρ.weights_sum hξ hξ' hβ

include h in
theorem strip_negative_test (hξ' : ξ < 1) :
    ∃ D : ℂ → Matrix e d ℂ, StripFlow D ∧
      (∀ z : ℂ, z.re = 0 → ((D z)ᴴ * D z).trace = 1) ∧
      (∀ z : ℂ, z.re = 1 → ‖D z‖ ≤ 1) ∧
      (Y * D ξ).trace = ((∑ i, ρ.weights i ^ (1 - ξ / 2) : ℝ) : ℂ) := by
  obtain ⟨U, V, hu, _, hv, hy⟩ := spectral_rows ρ Y h
  let g (z : ℂ) (i : d) := stripPower (ρ.weights i) (-z)
  refine ⟨fun z => Vᴴ * Matrix.diagonal (g z) * Uᴴ, ?_, ?_, ?_, ?_⟩
  · have hg := power_flow ρ.weights ρ.weights_nonneg ρ.weights_sum (fun z => -z)
      differentiable_id.neg (fun z hz => by rw [Complex.neg_re]; exact neg_le_neg hz.2)
    exact stripFlow_mul (stripFlow_mul (stripFlow_const Vᴴ) hg) (stripFlow_const Uᴴ)
  · intro z hz
    have hzero (i : d) (hi : ρ.weights i = 0) : star (g z) i = 0 := by
      simp [g, stripPower, hi]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc U,
      spectral_rows_trace ρ U V hu hv _ _ hzero]
    refine (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans ?_
    exact left_power ρ.weights ρ.weights_nonneg ρ.weights_sum (-z) (by simp [hz])
  · intro z hz
    apply right_dual U V (spectral_unitary_norm U hu) (spectral_rows_norm ρ V hv)
    intro i
    exact stripPower_norm_le_one (ρ.weights_nonneg i)
      (mass_le_one ρ.weights ρ.weights_nonneg ρ.weights_sum i) (show -1 ≤ (-z).re by simp [hz])
  · rw [hy, spectral_rows_trace ρ U V hu hv _ _ (fun i hi => by simp [hi])]
    exact stripPower_negative_sum ρ.weights ρ.weights_nonneg hξ'

end Delayed.Proof

end

section

/- Delayed.Proof.StripTransfer -/
/-!
# A scalar test for the uniform entropy estimate

Given two channel outputs, the lower bound at the interior point
compares their spectra. The boundary inequalities only involve the
number of sites and the cost of an individual reflection.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Complex.HadamardThreeLines
open scoped NNReal
namespace Delayed.Proof

variable {o : Type} [Fintype o] [DecidableEq o]

def StripTest (ρ σ : DensityMatrix o) (s : ℕ) (ξ K : ℝ) (β : ℝ≥0) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (verticalStrip 0 1) ∧
  ContinuousOn f (verticalClosedStrip 0 1) ∧
  BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) ∧
  (∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1) ∧
  (∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ (1 + ξ*K)^s) ∧
  (∑ i, ρ.weights i ^ (β:ℝ)) ^ ((1-ξ)/2) * (∑ i, σ.weights i ^ (1-ξ/2)) ≤ ‖f ξ‖

theorem strip_transfer {ρ σ : DensityMatrix o} {n m p : ℕ} {ξ K R : ℝ} {β : ℝ≥0}
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hK : 0 ≤ K) (hβ : 1 < β) (hb : (β:ℝ) = 1 / (1-ξ))
    (cost : 2 * ξ * K / Real.log 2 ≤ 1 / (2*(p:ℝ)))
    (f : ℂ → ℂ) (test : StripTest ρ σ (n*m) ξ K β f)
    (h : R ≤ renyiBits 1 σ) :
    R - (n:ℝ)*m/(2*p) ≤ renyiBits β ρ := by
  obtain ⟨hd,hc,hbnd,left,right,inner⟩ := test
  have t := inner.trans (strip_bound (n*m) hξ hξ' hK f hd hc hbnd left right)
  refine le_trans (sub_le_sub h ?_) (strip_entropy ρ σ (n*m) hξ hξ' hβ hb t)
  rw [Nat.cast_mul]
  convert! mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ (n:ℝ)*m) using 1 <;> ring

end Delayed.Proof

end

section

/- Delayed.Proof.StripWitness -/
/-!
# A scalar witness from a family of projections

The product need only fix the initial amplitude factor by factor, and
send every matrix into the amplitude space. Its value on the first
spectral test determines the output used in the second test.
-/

set_option autoImplicit false
open Nonadditivity.Entropy
open scoped Matrix Matrix.Norms.L2Operator NNReal
namespace Delayed.Proof

variable {ι d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
local notation "Mat" => Matrix d e ℂ

theorem matrix_strip_test (out : ι → DensityMatrix d)
    (Ps : List (Mat →ₗ[ℂ] Mat)) {L : ℝ} (hp : ∀ P ∈ Ps, StripProjection P L) (hL : 0 ≤ L)
    (cover : ∀ (X : Mat) (c : ℂ), let Z := c • projectList Ps X
      (Z * Zᴴ).trace = 1 → ∃ τ, Z * Zᴴ = (out τ).matrix)
    (ρ : ι) (Y : Mat) (hY : Y * Yᴴ = (out ρ).matrix) (fixed : ∀ P ∈ Ps, P Y = Y)
    {ξ : ℝ} {β : ℝ≥0} (hξ : 0 < ξ) (hξ' : ξ < 1) (hb : (β:ℝ) = 1 / (1-ξ)) :
    ∃ τ f, StripTest (out ρ) (out τ) Ps.length ξ (1+2*L) β f := by
  obtain ⟨X, hx, hx₀, hx₁, hxξ⟩ := strip_positive_test (out ρ) Y hY hξ hξ' hb
  let W := projectList Ps (X ξ)
  let M := (∑ i, (out ρ).weights i ^ (β:ℝ)) ^ ((1-ξ)/2)
  have hm : 0 < M := Real.rpow_pos_of_pos
    (sum_rpow_pos _ (out ρ).weights_nonneg (out ρ).weights_sum _) _
  have hlen : M ≤ traceLength W := by
    have hu : traceLength Y = 1 := traceLength_unit (hY ▸ (out ρ).normalized)
    have h := traceLength_cauchy W Y
    rw [hu, mul_one, show (W * Yᴴ).trace = (M : ℂ) from
      (strip_product_pair Ps hp Y fixed (X ξ)).trans hxξ,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm] at h
    exact h
  have hw := hm.trans_le hlen
  let Z := (traceLength W : ℂ)⁻¹ • W
  obtain ⟨hz, he⟩ := traceLength_normalize W hw
  obtain ⟨τ, gram⟩ := cover (X ξ) (traceLength W : ℂ)⁻¹ hz
  obtain ⟨D, hd, hd₀, hd₁, hdξ⟩ := strip_negative_test (out τ) Z gram hξ'
  obtain ⟨diff, cont, bdd⟩ :=
    stripFlow_trace (stripFlow_mul (strip_product_flow Ps hξ hx) hd)
  refine ⟨τ, fun z => (stripProduct Ps ξ z (X z) * D z).trace,
    diff, cont, bdd, ?_, ?_, ?_⟩
  · intro z h
    have hu : traceLength (D z)ᴴ = 1 := traceLength_unit (by
      rw [Matrix.conjTranspose_conjTranspose, hd₀ z h])
    have t := traceLength_cauchy (stripProduct Ps ξ z (X z)) (D z)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, strip_product_left Ps hp hξ z h,
      traceLength_unit (hx₀ z h), hu, one_mul] at t
    exact t
  · intro z h
    exact (strip_product_right Ps hp hL hξ z h (hx₁ z h) (D z)).trans
      (mul_le_of_le_one_right (by positivity) (hd₁ z h))
  · have hs : 0 ≤ ∑ i, (out τ).weights i ^ (1-ξ/2) :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg ((out τ).weights_nonneg i) _)
    try dsimp only
    rw [strip_product_center Ps hξ]
    change M * _ ≤ ‖(W * D ξ).trace‖
    change W = (traceLength W : ℂ) • Z at he
    rw [he, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hdξ, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hw, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right hlen hs

end Delayed.Proof

end

section

/- Delayed.Proof.SiteTransfer -/
/-!
# From product amplitudes to analytic strip tests

An ancillary copy of the input space occupies the column index.
This treats all input density matrices at once.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix Matrix.Norms.L2Operator NNReal
namespace Delayed.Proof

variable {I F K d : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  [Fintype K] [DecidableEq K] [Fintype d] [DecidableEq d]

theorem site_strip_test
    (T : KrausChannel d ((I → F) × d) (I → K))
    (U : (I → K) → unitary (Matrix d d ℂ)) (w : F × K → ℝ)
    (hu : SiteControl U) (hw : ∀ x, 0 ≤ w x) (h : ∑ x, w x^2 = 1)
    {L : ℝ} (hL : (∑ x, w x)^2 ≤ L)
    (ht : ∀ A x r t, untwist U (channelAmplitude T A) x r t = (∏ j, (w (x j) : ℂ)) * A r t)
    {ξ : ℝ} {β : ℝ≥0} (hξ : 0 < ξ) (hξ' : ξ < 1) (hb : (β:ℝ) = 1 / (1-ξ))
    (ρ : DensityMatrix d) :
    ∃ τ f, StripTest (T.output ρ) (T.output τ) (Fintype.card I) ξ (1+2*L) β f := by
  let l := (Finset.univ : Finset I).toList
  let Ps := l.map (siteProjection U w)
  have len : Ps.length = Fintype.card I := by simp [Ps, l]
  have hp : ∀ P ∈ Ps, StripProjection P L := by
    intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    exact siteProjection_strip U w i hu hw h hL
  obtain ⟨x, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ρ.weights_sum.trans_ne one_ne_zero)
  letI : Nonempty d := ⟨x⟩
  obtain ⟨A, hA⟩ := exists_channelAmplitude T ρ
  rw [← len]
  refine matrix_strip_test T.output Ps hp ((sq_nonneg _).trans hL) ?_
    ρ (channelAmplitude T A) hA ?_ hξ hξ' hb
  · intro X c Z hZ
    obtain ⟨B, hB⟩ := siteProjection_range U w h l (fun j => by simp [l]) X
    have eq : projectList Ps X = channelAmplitude T B := by
      apply untwist_injective U
      funext x
      ext r t : 1
      exact (hB x r t).trans (ht B x r t).symm
    have hz : Z = channelAmplitude T (c • B) := by
      rw [channelAmplitude_smul, ← eq]
    rw [hz] at hZ ⊢
    exact output_of_channelAmplitude T (c • B) hZ
  · intro P hP
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    exact siteProjection_fixed U w h i _ A (ht A)

end Delayed.Proof

end

section

/- Delayed.Proof.StripReindex -/
/-!
# Relabeling the states in a strip test

Both spectral factors depend only on the multiset of eigenvalues. The
analytic test function and its boundary bounds remain unchanged.
-/

open Nonadditivity.Entropy
open scoped NNReal ComplexOrder

namespace Delayed.Proof

variable {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']

theorem power_sum_reindex (ρ : DensityMatrix d) (e : d ≃ d') (r : ℝ) :
    (∑ i, (ρ.reindex e).weights i ^ r) = ∑ i, ρ.weights i ^ r := by
  have hc : (ρ.reindex e).matrix.charpoly = ρ.matrix.charpoly :=
    Matrix.charpoly_reindex e ρ.matrix
  have he := (ρ.reindex e).positive.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hs := congrArg (fun s : Multiset ℂ => (s.map fun z => z.re ^ r).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hs
  exact hs.symm

theorem stripTest_of_reindex (ρ σ : DensityMatrix d) (e : d ≃ d')
    {s : ℕ} {ξ K : ℝ} {β : ℝ≥0} {f : ℂ → ℂ}
    (h : StripTest (ρ.reindex e) (σ.reindex e) s ξ K β f) :
    StripTest ρ σ s ξ K β f := by
  simpa only [StripTest, power_sum_reindex] using! h

end Delayed.Proof

end

section

/- Delayed.Proof.MaskStrip -/
/-!
# A strip test for every word of split masks

Flatten all coordinates of the word before interpolating. The cost
depends only on the number of hidden samples at a single coordinate,
irrespective of the multiplier chosen at each use.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix NNReal
namespace Delayed.Proof

variable {ζ d : Type} [Fintype d] [DecidableEq d] {p m n : ℕ} [Fact p.Prime]
  (a b q : ℕ) (ha : 0 < a) (hq : 0 < q) (hs : a*p + b*q*p ≤ p^4)
  {ξ : ℝ} {β : ℝ≥0}

include hs in
theorem mask_strip_test (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hu : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y).val * (U z).val = c • (U (y+z)).val)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hb : (β:ℝ) = 1 / (1-ξ)) (ρ : DensityMatrix d) :
    let T := splitMask p a b q ha hq U
    ∃ τ f, StripTest (T.output ρ) (T.output τ) m ξ (1+2*(p:ℝ)^4) β f := by
  intro T
  have budget : (∑ x, maskRoot p a b q x)^2 ≤ (p:ℝ)^4 :=
    (maskRoot_budget p a b q ha hq).trans (by exact_mod_cast hs)
  simpa only [Fintype.card_fin] using!
    site_strip_test T _ (maskRoot p a b q) (projective_siteControl (maskNoise p a b q) U hu)
      (maskRoot_nonneg p a b q) (maskRoot_unit p a b q ha hq) budget
      (maskAmplitude_entry p a b q ha hq U) hξ hξ' hb ρ

include hs in
theorem word_strip_test (F : ζ → (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hF : ∀ r y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (F r y).val * (F r z).val = c • (F r (y+z)).val) (z : Fin n → ζ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hb : (β:ℝ) = 1 / (1-ξ)) :
    let S := wordChannel (fun r => splitMask p a b q ha hq (F r)) n z
    ∀ ρ, ∃ τ f, StripTest (S.output ρ) (S.output τ) (n*m) ξ (1+2*(p:ℝ)^4) β f := by
  intro S ρ
  obtain ⟨U, hu, Ei, Eo, hout⟩ := flatten_mask a b q ha hq F hF z
  obtain ⟨τ, f, test⟩ := mask_strip_test a b q ha hq hs U hu hξ hξ' hb (ρ.reindex Ei)
  refine ⟨τ.reindex Ei.symm, f, stripTest_of_reindex _ _ Eo ?_⟩
  unfold S
  have he : (τ.reindex Ei.symm).reindex Ei = τ :=
    Nonadditivity.StateEnsembles.density_reindex_symm τ Ei.symm
  rw [← hout, ← hout, he]
  exact test

end Delayed.Proof

end

section

/- Delayed.Proof.WordFrame -/
/-!
# Recovery frames for prescribed Weyl matrices

The catalogue supplies a completion rule for each form. Giving that rule
as an explicit argument keeps the form and the physical representation
unchanged when constructing a family of frames.
-/

noncomputable section
namespace Delayed.Proof

open Nonadditivity Nonadditivity.LocalChart Nonadditivity.DeterministicFrequency
open Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

/-- A mask completion with nonsingular cores and bounded mean cost. -/
structure WordCore (L : Forms p m) (Q : QualitativeParameters.Bounds p)
    (C : (Fin m → Bool) → Finset (Fin m)) : Prop where
  contains : ∀ b, Collision.trueSites b ⊆ C b
  regular : ∀ b, CoreCompletion.radical (ChartCore.matrix L).toBilin'
    (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (C b)) = ⊥
  mean : MaskDerivative.mean (NonadditiveMeanCore.added C) Q.l ≤ Real.sqrt m

theorem exists_word_core (L : Forms p m) (two : (2 : ZMod p) ≠ 0)
    (Q : QualitativeParameters.Bounds p) (regular : LinearMap.ker (ChartCore.matrix L).toBilin' = ⊥)
    (ok : CurrentPasses Q.u Q.l L) :
    ∃ C, WordCore L Q C := by
  have hl : Q.l ∈ Set.Icc 0 1 :=
    ⟨by linarith only [Q.retention_lo], by linarith only [Q.retention_hi]⟩
  obtain ⟨C, inc, reg, cost⟩ := NonadditiveMeanCore.complete_of_mean (ChartCore.matrix L).toBilin'
    (ChartCore.matrix_isAlt L two).isRefl
    (fun x hx => LinearMap.ker_eq_bot'.mp regular x (LinearMap.ext hx)) hl ok.2.1
  refine ⟨C, inc, reg, ?_⟩
  have h := cost 1
  rwa [NonadditiveMeanCore.block_mean C inc, Nat.cast_one, one_mul, one_mul] at h

/-- The structural list field covers all colorings by counting every word.
The sharp bound on regular queries is supplied separately by `CurrentPasses`. -/
def wordFrame (L : Forms p m) (two : (2 : ZMod p) ≠ 0) (hm : Even m)
    (regular : LinearMap.ker (ChartCore.matrix L).toBilin' = ⊥)
    (X : CoreTensor.Representation (ChartCore.matrix L).toBilin' (Fin (p^(m/2))))
    {Q : QualitativeParameters.Bounds p} (C : (Fin m → Bool) → Finset (Fin m))
    (hC : WordCore L Q C) : RecoveryFrame p m where
  J := L
  R := Fin (p^(m/2))
  two_ne_zero := two
  regular_form := LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr regular
  physical := X
  cardinality := Dilation.word_card p m hm
  C := C
  contains := hC.contains
  core_regular := hC.regular
  wordCount := p^m
  wordCount_pos := pow_pos (Fact.out : p.Prime).pos _
  lists := by
    intro c _ D _
    exact (Finset.card_le_univ _).trans (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _)))

theorem exists_word_frame (L : Forms p m) (two : (2 : ZMod p) ≠ 0) (hm : Even m)
    (Q : QualitativeParameters.Bounds p) (regular : LinearMap.ker (ChartCore.matrix L).toBilin' = ⊥)
    (ok : CurrentPasses Q.u Q.l L)
    (X : CoreTensor.Representation (ChartCore.matrix L).toBilin' (Fin (p^(m/2)))) :
    ∃ A : RecoveryFrame p m, A.J = L ∧
      MaskDerivative.mean (NonadditiveMeanCore.added A.C) Q.l ≤ Real.sqrt m ∧
      NonadditiveList.OnWeightedForm A.J (NonadditiveList.weightedWordCutoff p) := by
  obtain ⟨C, hC⟩ := exists_word_core L two Q regular ok
  exact ⟨wordFrame L two hm regular X C hC, rfl, hC.mean, ok.2.2⟩

end Delayed.Proof

end
end

section

/- Delayed.Proof.WordDeficit -/
/-!
# Conditional entropy for a word of different mask channels

The recovery frame for each block is built with the prescribed physical
matrices. The product system in the entropy estimate therefore uses the
actual displacements of the word.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.DeterministicFrequency Nonadditivity.DeterministicCatalogue
open Nonadditivity.CoreTensor Nonadditivity.PhysicalSprinkling Nonadditivity.BlockCoordinates
open scoped Matrix.Norms.L2Operator Classical

namespace Delayed.Proof

variable {p m n : ℕ} [Fact p.Prime]

theorem word_deficit (big : 336 ≤ Real.log (p:ℝ)) (size : p^16 ≤ m)
    (hm : Even m) (hn : 0 < n) (two : (2:ZMod p) ≠ 0) (Q : QualitativeParameters.Bounds p)
    (J : Fin n → Forms p m) (e : ℕ)
    (regular : ∀ j, LinearMap.ker (ChartCore.matrix (J j)).toBilin' = ⊥)
    (ok : ∀ j, CurrentPasses Q.u Q.l (J j))
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) Q.u‖ ≤
      (2:ℝ)^e * (Real.sqrt (1+Q.k*Q.u^2))^m)
    (B : Fin n → LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (eq : ∀ j, B j = (ChartCore.matrix (J j)).toBilin')
    (alt : ∀ j, (B j).IsAlt) (nd : ∀ j, (B j).Nondegenerate)
    (X : ∀ j, Representation (B j) (Fin (p^(m/2))))
    (ρ : Entropy.DensityMatrix (Fin n → Fin (p^(m/2)))) :
    let S := productSystem (fun j => SprinklingChart.system (B j) (alt j) (nd j) two
      (X j) (Dilation.word_card p m hm))
    MaskDerivative.mean (deficit S ρ) Q.l ≤ ((n*m:ℕ):ℝ) *
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + (e:ℝ)*Real.log 2/m - Real.log 2*sharpShortfall p) := by
  have hB : B = fun j => (ChartCore.matrix (J j)).toBilin' := funext eq
  clear eq
  subst B
  choose C hC using fun j => exists_word_core (J j) two Q (regular j) (ok j)
  let A (j : Fin n) := wordFrame (J j) two hm (regular j) (X j) (C j) (hC j)
  have pos := (pow_pos (Fact.out : p.Prime).pos 16).trans_le size
  have hd := Dilation.word_card p m hm
  let F := fun j => (ChartCore.matrix (J j)).toBilin'
  let Y := manyRepresentation F X
  have raw := DeterministicEntropy.Physical.wide_mask_deficit A two Y
    (cardinality n hd) Q (by rwa [Q.L_eq]) pos hn
    (NonadditiveAdmissibility.wide_form_size big size).1 ρ ((e:ℝ)*Real.log 2/m)
    (by positivity) (fun j => (hC j).mean) (fun j => (ok j).2.2)
    (word_moment J X two Q pos e pass ρ)
  try dsimp only
  rw [← many_system_eq F alt nd X two hd]
  exact raw

end Delayed.Proof

end

section

/- Delayed.Proof.ScaledMask -/
/-!
# The order-one bound for every word of scaled masks

Fourier labels are rescaled separately in each position. No change of
the displacement distribution or the reported sublabels is required.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.DeterministicCatalogue
open Nonadditivity.DeterministicFrequency Nonadditivity.CoreTensor
open scoped Matrix.Norms.L2Operator Classical
namespace Delayed.Proof

variable {p m e : ℕ} [Fact p.Prime]

theorem scaled_mask_rate (a b q : ℕ) (ha : 0 < a) (hq : 0 < q) (Q : QualitativeParameters.Bounds p)
    (hl : Q.l = (a:ℝ)/(a+(b:ℝ))) (hr : (q:ℝ) = Q.root)
    (big : 336 ≤ Real.log (p:ℝ)) (hm : Even m) (size : p^16 ≤ m) (he : e ≤ m / p)
    (J : Forms p m) (alt : (ChartCore.matrix J).toBilin'.IsAlt)
    (nd : (ChartCore.matrix J).toBilin'.Nondegenerate)
    (pass : ∀ r : (ZMod p)ˣ, let L := (r : ZMod p) • J
      LinearMap.ker (ChartCore.matrix L).toBilin' = ⊥ ∧ CurrentPasses Q.u Q.l L ∧
      ‖RandomMoment.radialOperator L Q.u‖ ≤ (2:ℝ)^e * (Real.sqrt (1+Q.k*Q.u^2))^m)
    (X : ∀ r : (ZMod p)ˣ, Representation ((r : ZMod p) • (ChartCore.matrix J).toBilin')
      (Fin (p^(m/2)))) (n : ℕ) (hn : 0 < n) (z : Fin n → (ZMod p)ˣ) :
    let U := scaledPhase (ChartCore.matrix J).toBilin' alt nd X
    let T := fun r => splitMask p a b q ha hq (U r)
    ∀ ρ, n * (m * maskTarget p a b q (Scalar.log2 (1+Q.k*Q.u^2)/2) + (m:ℝ)/p) ≤
      renyiBits 1 ((wordChannel T n z).output ρ) := by
  intro U T ρ
  let B := (ChartCore.matrix J).toBilin'
  have two := odd_characteristic big
  let M (r : (ZMod p)ˣ) := ((r⁻¹ : (ZMod p)ˣ) : ZMod p) • B
  let S (r : (ZMod p)ˣ) := SprinklingChart.system (M r) (scaled_alt B alt r⁻¹)
    (scaled_nondegenerate B nd r⁻¹) two (maskRepresentation B X r) (Dilation.word_card p m hm)
  have same : T = fun r => splitMask p a b q ha hq (S r).U := by
    funext r
    exact congrArg (splitMask p a b q ha hq) (funext (maskRepresentation_displacement B alt nd X r)).symm
  let σ := ρ.reindex (FreeBridge.chainTupleEquiv _ n)
  have bound := word_deficit big size hm hn two Q
    (fun k => (((z k)⁻¹ : (ZMod p)ˣ) : ZMod p) • J) e
    (fun k => (pass (z k)⁻¹).1) (fun k => (pass (z k)⁻¹).2.1) (fun k => (pass (z k)⁻¹).2.2)
    (fun k => M (z k)) (fun k => (scaled_chart J (z k)⁻¹).symm)
    (fun k => scaled_alt B alt (z k)⁻¹) (fun k => scaled_nondegenerate B nd (z k)⁻¹)
    (fun k => maskRepresentation B X (z k)) σ
  rw [← wordTuple_renyiBits T n z, same]
  exact mask_rate big hm ((pow_pos (Fact.out : p.Prime).pos 16).trans_le size) he Q hr _ _
    (mask_entropy a b q ha hq hl S z σ) bound

end Delayed.Proof

end

section

/- Delayed.Proof.SimultaneousForms -/
/-!
# Choosing a form whose nonzero multiples pass all tests

We charge singularity and all catalogue failures separately for each
multiplier. Even with this overcount, the exceptional fraction for a
single multiplier is strictly less than `1 / (p - 1)`.
-/

namespace Delayed.Proof

open Finset Nonadditivity Nonadditivity.DeterministicCatalogue
open Nonadditivity.DeterministicFrequency

variable {p m : ℕ}

/-- The margin between `1/(p-1)` and the singular fraction is `1/(p²-1)`. -/
private theorem form_margin (hp : 40000 ≤ p) (size : p^16 ≤ m) :
    (p:ℝ) / ((p:ℝ)^2 - 1) + 3 * (m:ℝ)⁻¹ + ((p:ℝ)^m)⁻¹ < 1 / ((p:ℝ) - 1) := by
  have hp4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  have hp2 : 0 < (p:ℝ)^2 - 1 := by nlinarith
  have hm3 : (p:ℝ)^3 ≤ m := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < p by omega) (by decide : 3 ≤ 16)).trans size
  have hwidth : 4 * ((p:ℝ)^2 - 1) < m := by
    linarith only [hm3, mul_le_mul_of_nonneg_right hp4 (sq_nonneg (p:ℝ))]
  have hm : 0 < (m:ℝ) := by linarith
  have small : ((p:ℝ)^m)⁻¹ ≤ (m:ℝ)⁻¹ := by
    apply inv_anti₀ hm
    exact_mod_cast (m.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ p by omega) m))
  have tail : 4 * (m:ℝ)⁻¹ < 1 / ((p:ℝ)^2 - 1) := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hm hp2, one_mul]
    exact hwidth
  have split : (p:ℝ) / ((p:ℝ)^2 - 1) + 1 / ((p:ℝ)^2 - 1) = 1 / ((p:ℝ) - 1) := by
    rw [← add_div, div_eq_div_iff hp2.ne' hp1.ne']
    ring
  linarith only [small, tail, split]

variable [Fact p.Prime]

private theorem avoid_multiples (A : Finset (Forms p m))
    (ha : (A.card:ℝ) / Fintype.card (Forms p m) < 1 / ((p:ℝ) - 1)) :
    ∃ J : Forms p m, ∀ r : (ZMod p)ˣ, (r : ZMod p) • J ∉ A := by
  classical
  let bad (r : (ZMod p)ˣ) := univ.filter fun J : Forms p m => (r : ZMod p) • J ∈ A
  have hcard (r : (ZMod p)ˣ) : (bad r).card ≤ A.card :=
    card_le_card_of_injOn (fun J => (r : ZMod p) • J)
      (fun _ h => (mem_filter.mp h).2) (smul_right_injective (Forms p m) r.ne_zero).injOn
  have hp1 : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hlt : (univ.biUnion bad).card < (univ : Finset (Forms p m)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul _ _ A.card fun r _ => hcard r)
    rw [card_univ, card_univ, Fintype.card_units, ZMod.card]
    have h := (div_lt_div_iff₀ (by positivity) hp1).mp ha
    rw [one_mul, mul_comm] at h
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    exact h
  obtain ⟨J, _, hj⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨J, fun r hr => hj (mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr ⟨mem_univ _, hr⟩⟩)⟩

/-- All nonzero multiples avoid the supplied exceptional set, are nonsingular,
and pass the current catalogue for the *same* parameters. -/
theorem simultaneous_forms (big : 336 ≤ Real.log (p:ℝ)) (hp : 40000 ≤ p)
    (hm : Even m) (size : p^16 ≤ m) (Q : QualitativeParameters.Bounds p)
    (E : Finset (Forms p m))
    (hE : (E.card:ℝ) / Fintype.card (Forms p m) ≤ ((p:ℝ)^m)⁻¹) :
    ∃ J : Forms p m, ∀ r : (ZMod p)ˣ, let L := (r : ZMod p) • J
      L ∉ E ∧ LinearMap.ker (ChartCore.matrix L).toBilin' = ⊥ ∧ CurrentPasses Q.u Q.l L := by
  classical
  have large : 400 ≤ m := (by decide : 400 ≤ 2^16).trans
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 16).trans size)
  have sing := NonadditiveForm.singular_fraction (show 0 < m by omega) hm (odd_characteristic big)
  have fail := current_unconditioned_failure big large hm ⟨Q.u_pos.le, Q.u_lt_one.le⟩
    (show Q.l ∈ Set.Icc 0 1 from ⟨by linarith only [Q.retention_lo], by linarith only [Q.retention_hi]⟩)
  let S := ChartCore.singular (ZMod p) m
  let F := univ.filter fun J : Forms p m => ¬CurrentPasses Q.u Q.l J
  have hbad : (((S ∪ F) ∪ E).card:ℝ) / Fintype.card (Forms p m) < 1 / ((p:ℝ) - 1) := by
    have count := (card_union_le (S ∪ F) E).trans (Nat.add_le_add_right (card_union_le S F) _)
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity))
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
    exact (add_le_add (add_le_add sing fail) hE).trans_lt (form_margin hp size)
  obtain ⟨J, hj⟩ := avoid_multiples _ hbad
  refine ⟨J, fun r => ?_⟩
  have h := hj r
  simp only [mem_union, not_or] at h
  exact ⟨h.2, by simpa [S, ChartCore.singular] using! h.1.1,
    not_not.mp fun hfail => h.1.2 (mem_filter.mpr ⟨mem_univ _, hfail⟩)⟩

end Delayed.Proof

end

section

/- Delayed.Proof.UniformForms -/
/-!
# One form for all multiplier words

The regular norm tail applies to all upper triangular tables.
Combining it with the catalogue tests before the union bound
keeps the width and the error fixed over all nonzero multiples.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.RandomMoment Nonadditivity.DeterministicFrequency
open Nonadditivity.DeterministicCatalogue Finset
open scoped Classical Matrix.Norms.L2Operator

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime]

theorem uniform_forms (big : 336 ≤ Real.log (p:ℝ)) (hp : 40000 ≤ p)
    (hm : Even m) (size : p^16 ≤ m) (Q : QualitativeParameters.Bounds p) :
    let e := 10000 * (Nat.clog 2 p)^2
    let H := 1 + Q.k * Q.u^2
    ∃ J : Forms p m, (ChartCore.matrix J).toBilin'.IsAlt ∧
      (ChartCore.matrix J).toBilin'.Nondegenerate ∧
      ∀ r : (ZMod p)ˣ, let L := (r : ZMod p) • J
        LinearMap.ker (ChartCore.matrix L).toBilin' = ⊥ ∧ CurrentPasses Q.u Q.l L ∧
        ‖radialOperator L Q.u‖ ≤ (2:ℝ)^e * (Real.sqrt H)^m := by
  intro e H
  let T := (2:ℝ)^e * (Real.sqrt H)^m
  let E := univ.filter (fun J : Forms p m => T ≤ ‖radialOperator J Q.u‖)
  obtain ⟨J, hJ⟩ := simultaneous_forms big hp hm size Q E (radial_tail big hp size Q)
  have alt := ChartCore.matrix_isAlt J (odd_characteristic big)
  have reg : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ := by
    simpa using! (hJ 1).2.1
  refine ⟨J, alt, alt.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp reg x (LinearMap.ext hx)), fun r => ?_⟩
  obtain ⟨outside, hk, ok⟩ := hJ r
  exact ⟨hk, ok, (lt_of_not_ge fun h => outside (mem_filter.mpr ⟨mem_univ _, h⟩)).le⟩

end Delayed.Proof

end


