-- Prove2me | Definitions.hex_f5.hex_6d.Def_DVFactors
-- name    : DVFactors
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:11:58.256772+00:00
-- url     : https://prove2.me/theorems/f56d6922-fa26-5bb2-ac0f-98a938ceca28
-- title:
--   Fourier estimates for products of masked channels
-- statement:
--   The Fourier expansion is taken separately on each output flag. Its phases identify which labels can contribute to a product. Separating the possible labels controls both their number and the mass of an individual factor.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.BellSupport, Delayed.Proof.BlockFourier, Delayed.Proof.SplitMask, Delayed.Proof.DifferenceLabels.

import Definitions.hex_83.hex_5b.Def_DVBranches
import Definitions.hex_0c.hex_38.Def_DVDilation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic

section

/- Delayed.Proof.BellSupport -/
/-!
# Covering the paired Bell output by its possible flags and differences

All Kraus columns with the same two flags and displacement difference
are scalar multiples of one vector. Counting a cover suffices. The
vectors need not be orthogonal and labels may repeat.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.BellOutput
open scoped Matrix Kronecker NNReal

namespace Delayed.Proof

variable {d F K D L G : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype F] [DecidableEq F] [Fintype K] [Fintype D] [DecidableEq D] [Fintype L]
  [AddCommGroup G]

omit [Nonempty d] in
private theorem bell_image (U : G → unitary (Matrix d d ℂ)) (ph : G → G → ℂ)
    (h₀ : (U 0 : Matrix d d ℂ) = 1)
    (hm : ∀ u v, (U u : Matrix d d ℂ) * (U v : Matrix d d ℂ) =
      ph u v • (U (u+v) : Matrix d d ℂ))
    (ha : ∀ u, (U u : Matrix d d ℂ)ᴴ = (U (-u) : Matrix d d ℂ)) (x y : G) :
    ∃ c : ℂ, ((U x : Matrix d d ℂ) ⊗ₖ (conjugateUnitary (U y) : Matrix d d ℂ)) *ᵥ
      normalizedBellVector = c • Flagged.bellAmplitude (U (x-y)) := by
  have he : Flagged.bellAmplitude (U 0) = (bellVector : d × d → ℂ) := by
    rw [h₀]
    ext ⟨i,j⟩
    simp [Flagged.bellAmplitude, bellVector, Matrix.one_apply]
  have hd := Flagged.weyl_bell_displacement (fun a => (U a : Matrix d d ℂ)) ph hm ha 0 x y
  rw [he, zero_add] at hd
  unfold normalizedBellVector
  rw [Matrix.mulVec_smul]
  exact ⟨_, (congrArg (fun v => (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ) • v) hd).trans
    (smul_smul _ _ _)⟩

theorem bell_support (U : G → unitary (Matrix d d ℂ)) (ph : G → G → ℂ)
    (h₀ : (U 0 : Matrix d d ℂ) = 1)
    (hm : ∀ u v, (U u : Matrix d d ℂ) * (U v : Matrix d d ℂ) =
      ph u v • (U (u+v) : Matrix d d ℂ))
    (ha : ∀ u, (U u : Matrix d d ℂ)ᴴ = (U (-u) : Matrix d d ℂ))
    (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) (x : K → G) (f : K → F)
    (q : L → ℝ) (hq : ∀ l, 0 ≤ q l) (ht : ∑ l, q l = 1) (y : L → G) (g : L → D)
    {Z : Type} [Fintype Z] (decode : Z → F × D × G)
    (h : ∀ k l, ∃ z, decode z = (f k, g l, x k - y l)) :
    let P := Flagged.channel p hp hs (fun k => U (x k)) f
    let Q := Flagged.channel q hq ht (fun l => conjugateUnitary (U (y l))) g
    renyiBits 0 ((P.tensor Q).output bellState) ≤ Scalar.log2 (Fintype.card Z) := by
  intro P Q
  let col (a : F) (b : D) (u : G) :=
    ((selector (ι := d) a)ᴴ ⊗ₖ (selector (ι := d) b)ᴴ) *ᵥ Flagged.bellAmplitude (U u)
  refine renyi_zero_le_of_kraus_support (P.tensor Q) bellState normalizedBellVector
    (fun z => col (decode z).1 (decode z).2.1 (decode z).2.2) bellState_matrix ?_
  rintro ⟨k,l⟩
  obtain ⟨z, hz⟩ := h k l
  obtain ⟨c, hc⟩ := bell_image U ph h₀ hm ha (x k) (y l)
  refine ⟨z, (Real.sqrt (p k) : ℂ) * ((Real.sqrt (q l) : ℂ)*c), ?_⟩

  rw [hz]
  change (((selector (ι := d) (f k))ᴴ * ((Real.sqrt (p k) : ℂ) • (U (x k) : Matrix d d ℂ)))
      ⊗ₖ ((selector (ι := d) (g l))ᴴ * ((Real.sqrt (q l) : ℂ) •
        (conjugateUnitary (U (y l)) : Matrix d d ℂ)))) *ᵥ normalizedBellVector = _
  rw [Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, hc,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul, mul_assoc]

end Delayed.Proof

end

section

/- Delayed.Proof.BlockFourier -/
/-!
# Fourier coefficients in a fixed output flag

Restriction to a flag keeps precisely the Kraus operators reporting it.
The multiplier is for the unnormalized block, so its squared modulus
includes the square of the flag probability.
-/

open Nonadditivity Nonadditivity.Channels
open scoped Matrix

namespace Delayed.Proof

variable {d : Type} [Fintype d] [DecidableEq d]

theorem flagged_block_fourier {K F : Type} [Fintype K] [Fintype F] [DecidableEq F]
    (ω : K → ℝ) (hω : ∀ k, 0 ≤ ω k) (hs : ∑ k, ω k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F)
    (W : Matrix d d ℂ) (c : K → ℂ)
    (hc : ∀ k, (U k : Matrix d d ℂ)ᴴ * W * (U k : Matrix d d ℂ) = c k • W)
    (A : F) :
    (∑ k, let R := ((Flagged.channel ω hω hs U flag).kraus k).submatrix (Prod.mk A) id
          Rᴴ * W * R) = (∑ k, if flag k = A then (ω k : ℂ) * c k else 0) • W := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  have hk : ((Flagged.channel ω hω hs U flag).kraus k).submatrix (Prod.mk A) id =
      if flag k = A then (Real.sqrt (ω k) : ℂ) • (U k : Matrix d d ℂ) else 0 := by
    ext i j : 1
    by_cases h : flag k = A
    · subst A
      simp [Flagged.channel, Flagged.attach, Matrix.mul_apply, Matrix.conjTranspose_apply,
        selector, KrausChannel.randomUnitary]
    · simp [Flagged.channel, Flagged.attach, Matrix.mul_apply, Matrix.conjTranspose_apply,
        selector, h, Ne.symm h]
  dsimp only
  rw [hk]
  by_cases h : flag k = A
  · simp only [if_pos h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      hc, smul_smul, ← mul_assoc, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hω k)]
  · simp [h]

variable {p m q : ℕ} [Fact p.Prime]

theorem word_character (y v : Fin m → ZMod p) :
    ZMod.stdAddChar (∑ i, y i * v i) = ∏ i, ZMod.stdAddChar (v i * y i) := by
  have aux (s : Finset (Fin m)) :
      ZMod.stdAddChar (∑ i ∈ s, y i * v i) = ∏ i ∈ s, ZMod.stdAddChar (v i * y i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih, mul_comm (y i)]
  exact aux _

/-- The uniform probability of the public flag times its conditional Fourier multiplier. -/
noncomputable def partnerFactor (q : ℕ) (A : Fin m → (ZMod p)ˣ) (v : Fin m → ZMod p) : ℂ :=
  (Fintype.card (Fin m → (ZMod p)ˣ) : ℂ)⁻¹ * ∏ i, Dilation.coefficient q (A i) (v i)

private theorem partner_character (q : ℕ) (A : Fin m → (ZMod p)ˣ) (v : Fin m → ZMod p) :
    (∑ k : (Fin m → (ZMod p)ˣ) × (Fin m → Fin q), if k.1 = A then
      (SubsetCapacity.prob _ k : ℂ) *
        ZMod.stdAddChar (∑ i, Dilation.word k.1 k.2 i * v i) else 0) = partnerFactor q A v := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem A (Finset.mem_univ _)]
  · simp only [if_true, SubsetCapacity.prob, Complex.ofReal_inv, Complex.ofReal_natCast,
      word_character, Dilation.word, partnerFactor, Dilation.coefficient, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fun]
    rw [← Finset.mul_sum, Fintype.prod_sum]
    simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  · intro a _ ha
    simp [ha]

theorem partner_block_fourier [Nonempty d] (hq : 0 < q)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hconj : ∀ y v, (BellOutput.conjugateUnitary (U y) : Matrix d d ℂ)ᴴ * W v *
      (BellOutput.conjugateUnitary (U y) : Matrix d d ℂ) =
        ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (A : Fin m → (ZMod p)ˣ) (v : Fin m → ZMod p) :
    (∑ k, let R := ((Dilation.partner hq U).kraus k).submatrix (Prod.mk A) id
          Rᴴ * W v * R) = partnerFactor q A v • W v := by
  letI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let K := (Fin m → (ZMod p)ˣ) × (Fin m → Fin q)
  rw [← partner_character]
  exact flagged_block_fourier (SubsetCapacity.prob K)
    (fun _ => by unfold SubsetCapacity.prob; positivity) (SubsetCapacity.prob_sum K)
    (fun k => BellOutput.conjugateUnitary (U (Dilation.word k.1 k.2))) Prod.fst (W v)
    (fun k => ZMod.stdAddChar (∑ i, Dilation.word k.1 k.2 i * v i))
    (fun k => hconj (Dilation.word k.1 k.2) v) A

theorem partner_factor_sum (hq : 0 < q) (hqp : q ≤ p) (v : Fin m → ZMod p) :
    (∑ A, Complex.normSq (partnerFactor q A v)) =
      (Fintype.card (Fin m → (ZMod p)ˣ) : ℝ)⁻¹ *
      (((p : ℝ) - q) / ((q : ℝ) * ((p : ℝ) - 1))) ^
        (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  rw [← Dilation.independent_multipliers hq hqp v, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  simp only [partnerFactor, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
    map_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_fun, Nat.cast_pow, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end Delayed.Proof

end

section

/- Delayed.Proof.SplitMask -/
/-!
# The split mask channel

At a retained coordinate the sample consists of a sublabel. At a
discarded coordinate it also contains a uniform field element. The
receiver sees the summand and sublabel, while only the field element
enters the displacement.
-/

open Nonadditivity Nonadditivity.Channels

namespace Delayed.Proof

/-- One-coordinate probabilities, including the hidden displacement. -/
noncomputable def maskWeight (p a b q : ℕ) [Fact p.Prime] :
    Fin (a * p) ⊕ (Fin (b * q) × ZMod p) → ℝ
  | .inl _ => (q : ℝ) / (((a : ℝ) + b) * q * p)
  | .inr _ => 1 / (((a : ℝ) + b) * q * p)

theorem maskWeight_nonneg (p a b q : ℕ) [Fact p.Prime]
    (k : Fin (a * p) ⊕ (Fin (b * q) × ZMod p)) : 0 ≤ maskWeight p a b q k := by
  cases k <;> simp only [maskWeight] <;> positivity

theorem maskWeight_rational (p a b q : ℕ) [Fact p.Prime]
    (k : Fin (a * p) ⊕ (Fin (b * q) × ZMod p)) :
    (maskWeight p a b q k : ℂ) ∈ rationalEntries := by
  cases k
  · simpa [maskWeight] using! rationalEntries.algebraMap_mem
      ((q : ℚ) / (((a : ℚ) + b) * q * p))
  · simpa [maskWeight] using! rationalEntries.algebraMap_mem
      (1 / (((a : ℚ) + b) * q * p))

theorem maskWeight_retained (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q) :
    (∑ i : Fin (a * p), maskWeight p a b q (.inl i)) = (a : ℝ) / (a + (b : ℝ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hab : (0 : ℝ) < (a : ℝ) + b := by positivity
  simp [maskWeight]
  field_simp

theorem maskWeight_sum (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q) :
    ∑ k, maskWeight p a b q k = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hab : (0 : ℝ) < (a : ℝ) + b := by positivity
  rw [Fintype.sum_sum_type, maskWeight_retained p a b q ha hq]
  simp [maskWeight, ZMod.card]
  field_simp

def maskReport (p a b q : ℕ) :
    Fin (a * p) ⊕ (Fin (b * q) × ZMod p) → Fin (a * p) ⊕ Fin (b * q)
  | .inl i => .inl i
  | .inr k => .inr k.1

def maskNoise (p a b q : ℕ) :
    Fin (a * p) ⊕ (Fin (b * q) × ZMod p) → ZMod p
  | .inl _ => 0
  | .inr k => k.2

/-- Independent split-mask samples drive the given displacement family. -/
noncomputable def splitMask {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((Fin m → Fin (a * p) ⊕ Fin (b * q)) × d)
      (Fin m → Fin (a * p) ⊕ (Fin (b * q) × ZMod p)) :=
  Flagged.independentChannel (maskWeight p a b q) (maskWeight_nonneg p a b q)
    (maskWeight_sum p a b q ha hq) (maskReport p a b q) (maskNoise p a b q) U

end Delayed.Proof

end

section

/- Delayed.Proof.DifferenceLabels -/
/-!
# Labels for the paired Bell output

On retained coordinates the interval index determines the difference
once the public multiplier is known. On discarded coordinates we store
the field difference itself. Coverage suffices for an upper rank bound.
-/

open Nonadditivity

namespace Delayed.Proof

def differenceReadout (p a b q : ℕ) {m : ℕ}
    (z : (Fin m → (Fin (a * p) × Fin q) ⊕ (Fin (b * q) × ZMod p)) ×
      (Fin m → (ZMod p)ˣ)) :
    (Fin m → Fin (a * p) ⊕ Fin (b * q)) × (Fin m → (ZMod p)ˣ) × (Fin m → ZMod p) :=
  ((fun i => Sum.map Prod.fst Prod.fst (z.1 i)), z.2, fun i =>
    match z.1 i with
    | .inl u => -((z.2 i : ZMod p) * (u.2.val : ZMod p))
    | .inr v => v.2)

theorem differenceReadout_cover (p a b q : ℕ) [Fact p.Prime] {m : ℕ}
    (k : Fin m → Fin (a * p) ⊕ (Fin (b * q) × ZMod p))
    (l : (Fin m → (ZMod p)ˣ) × (Fin m → Fin q)) :
    ∃ z, differenceReadout p a b q z =
      (maskReport p a b q ∘ k, l.1, (maskNoise p a b q ∘ k) - Dilation.word l.1 l.2) := by
  let label (i : Fin m) : (Fin (a * p) × Fin q) ⊕ (Fin (b * q) × ZMod p) :=
    match k i with
    | .inl u => .inl (u, l.2 i)
    | .inr v => .inr (v.1, v.2 - Dilation.word l.1 l.2 i)
  refine ⟨(label, l.1), Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · funext i
    simp only [differenceReadout, label, Function.comp_apply]
    cases k i <;> rfl
  · funext i
    simp only [differenceReadout, label, Pi.sub_apply, Function.comp_apply]
    cases k i <;> simp [maskNoise, Dilation.word]

theorem differenceReadout_card (p a b q m : ℕ) [Fact p.Prime] :
    Fintype.card ((Fin m → (Fin (a * p) × Fin q) ⊕ (Fin (b * q) × ZMod p)) ×
      (Fin m → (ZMod p)ˣ)) = p ^ m * ((a + b) * q) ^ m * (p - 1) ^ m := by
  have hc : a * p * q + b * q * p = p * ((a + b) * q) := by ring
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_units, ZMod.card, hc, mul_pow]

end Delayed.Proof

end

section

/- Delayed.Proof.MaskFlags -/
/-!
# The visible law of the split mask

At a retained site every sublabel has mass `1/((a+b)*p)`. At a discarded
site summing over the hidden field element gives mass `1/((a+b)*q)`.
Forgetting the sublabels recovers the independent Bernoulli mask.
-/

noncomputable section
namespace Delayed.Proof

open Finset Nonadditivity

/-- A product weight restricted to a prescribed sequence of reports factors
over the coordinates. The weights may be complex. -/
theorem prod_sum_fiber {I K F R : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [DecidableEq F] [CommSemiring R] (π : K → F) (w : I → K → R) (f : I → F) :
    (∑ k : I → K, if π ∘ k = f then ∏ i, w i (k i) else 0) =
      ∏ i, ∑ x : K, if π x = f i then w i x else 0 := by
  rw [Fintype.prod_sum (fun i x => if π x = f i then w i x else 0)]
  apply sum_congr rfl
  intro k _
  rw [Fintype.prod_ite_zero]
  simp only [funext_iff, Function.comp_apply]

def maskFlagProb (p a b q : ℕ) : Fin (a*p) ⊕ Fin (b*q) → ℝ
  | .inl _ => 1 / (((a:ℝ) + b)*p)
  | .inr _ => 1 / (((a:ℝ) + b)*q)

def maskFlagMass (p a b q : ℕ) {m : ℕ} (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) : ℝ :=
  ∏ i, maskFlagProb p a b q (f i)

variable (p a b q : ℕ) [Fact p.Prime]

theorem maskFlagProb_report (ha : 0 < a) (hq : 0 < q) (y : Fin (a*p) ⊕ Fin (b*q)) :
    (∑ x, if maskReport p a b q x = y then maskWeight p a b q x else 0) =
      maskFlagProb p a b q y := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hab : (0:ℝ) < (a:ℝ) + b := by positivity
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases y <;> simp [maskReport, maskWeight, maskFlagProb, ZMod.card] <;> field_simp

theorem maskFlag_report (ha : 0 < a) (hq : 0 < q) {m : ℕ}
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) :
    (∑ k, if maskReport p a b q ∘ k = f then ∏ i, maskWeight p a b q (k i) else 0) =
      maskFlagMass p a b q f := by
  rw [prod_sum_fiber (maskReport p a b q) (fun _ => maskWeight p a b q)]
  simp_rw [maskFlagProb_report p a b q ha hq]
  rfl

theorem maskFlagMass_pos (ha : 0 < a) (hq : 0 < q) {m : ℕ}
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) : 0 < maskFlagMass p a b q f := by
  have hp := (Fact.out : p.Prime).pos
  apply prod_pos
  intro i _
  cases f i <;> simp only [maskFlagProb] <;> positivity

theorem maskFlagProb_bit (ha : 0 < a) (hq : 0 < q) {l : ℝ} (hl : l = (a:ℝ)/(a+(b:ℝ)))
    (t : Bool) :
    (∑ y, if Sum.isLeft y = t then maskFlagProb p a b q y else 0) = MaskDerivative.bit l t := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hab : (0:ℝ) < (a:ℝ) + b := by positivity
  rw [Fintype.sum_sum_type]
  cases t <;> simp [maskFlagProb, MaskDerivative.bit, hl] <;> field_simp
  ring

theorem maskFlag_mean (ha : 0 < a) (hq : 0 < q) {l : ℝ} (hl : l = (a:ℝ)/(a+(b:ℝ)))
    {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    (∑ f, maskFlagMass p a b q f * g (Sum.isLeft ∘ f)) = MaskDerivative.mean g l := by
  have fiber (t : Fin m → Bool) :
      (∑ f, if Sum.isLeft ∘ f = t then maskFlagMass p a b q f else 0) =
        ∏ i, MaskDerivative.bit l (t i) := by
    unfold maskFlagMass
    rw [prod_sum_fiber Sum.isLeft (fun _ => maskFlagProb p a b q)]
    simp_rw [maskFlagProb_bit p a b q ha hq hl]
  unfold MaskDerivative.mean
  simp_rw [← fiber, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem maskFlagMass_sum (ha : 0 < a) (hq : 0 < q) (m : ℕ) :
    ∑ f : Fin m → Fin (a*p) ⊕ Fin (b*q), maskFlagMass p a b q f = 1 := by
  simp_rw [← maskFlag_report p a b q ha hq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [← Fintype.prod_sum (fun (_ : Fin m) => maskWeight p a b q)]
  simp [maskWeight_sum p a b q ha hq]

/-- The sublabel probability depends on the mask only through a product of
`q/p` over its retained coordinates. -/
theorem maskFlagMass_eq (ha : 0 < a) (hq : 0 < q) {m : ℕ}
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) :
    maskFlagMass p a b q f =
      ((((a:ℝ)+b)*q)^m)⁻¹ * ∏ i, if (f i).isLeft then (q:ℝ)/p else 1 := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hab : (0:ℝ) < (a:ℝ) + b := by positivity
  have he (y : Fin (a*p) ⊕ Fin (b*q)) : maskFlagProb p a b q y =
      (((a:ℝ)+b)*q)⁻¹ * (if y.isLeft then (q:ℝ)/p else 1) := by
    cases y <;> simp [maskFlagProb]
    field_simp
  unfold maskFlagMass
  simp_rw [he]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]

end Delayed.Proof

end
end

section

/- Delayed.Proof.MaskFlagsCollision -/
/-!
# The mask law under squared flag probabilities

Squaring a visible flag probability introduces a factor of `q/p` per
retained site, apart from the constant label normalization. The resulting
Bernoulli parameter is the radial weight `Q.u`.
-/

noncomputable section
namespace Delayed.Proof

open Finset Nonadditivity

variable (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q)
    (Q : QualitativeParameters.Bounds p) (hl : Q.l = (a:ℝ)/(a+(b:ℝ))) (hr : (q:ℝ) = Q.root)

include hr in
private theorem maskFlag_tilt (t : Bool) :
    MaskDerivative.bit Q.l t * (if t then (q:ℝ)/p else 1) =
      (1 + Q.k * Q.u^2)⁻¹ * MaskDerivative.bit Q.u t := by
  have hk := Q.kpos
  have hu := Q.u_pos
  have hp := (Fact.out : p.Prime).pos
  have hroot := Q.root_pos
  cases t
  · simp only [MaskDerivative.bit, Bool.false_eq_true, if_false, mul_one, Q.contact]
    field_simp
    ring
  · simp only [MaskDerivative.bit, if_true, Q.contact, Q.ratio, hr]
    field_simp

include ha hq hl hr

theorem maskFlag_square_mean {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    (∑ f, maskFlagMass p a b q f ^ 2 * g (Sum.isLeft ∘ f)) =
      ((((a:ℝ)+b)*q)^m)⁻¹ * ((1 + Q.k * Q.u^2)^m)⁻¹ * MaskDerivative.mean g Q.u := by
  let v (t : Fin m → Bool) := ∏ i, if t i then (q:ℝ)/p else 1
  have changeLaw (t : Fin m → Bool) :
      (∏ i, MaskDerivative.bit Q.l (t i)) * v t =
        ((1 + Q.k * Q.u^2)^m)⁻¹ * ∏ i, MaskDerivative.bit Q.u (t i) := by
    unfold v
    rw [← prod_mul_distrib]
    simp_rw [maskFlag_tilt p q Q hr]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow]
  calc
    _ = ((((a:ℝ)+b)*q)^m)⁻¹ *
        ∑ f, maskFlagMass p a b q f * (v (Sum.isLeft ∘ f) * g (Sum.isLeft ∘ f)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      have hmass : maskFlagMass p a b q f = ((((a:ℝ)+b)*q)^m)⁻¹ * v (Sum.isLeft ∘ f) :=
        maskFlagMass_eq p a b q ha hq f
      rw [hmass]
      ring
    _ = _ := by
      rw [maskFlag_mean p a b q ha hq hl (fun t => v t * g t)]
      simp only [MaskDerivative.mean, ← mul_assoc, changeLaw, mul_sum]

/-- Under the squared flag law, a nonzero frequency must survive at each
site of its support. -/
theorem maskFlag_collision {m : ℕ} (v : Fin m → ZMod p) :
    (∑ f : Fin m → Fin (a*p) ⊕ Fin (b*q),
      if ∀ i, v i ≠ 0 → (f i).isLeft = true then maskFlagMass p a b q f ^ 2 else 0) =
      ((((a:ℝ)+b)*q)^m)⁻¹ * ((1 + Q.k * Q.u^2)^m)⁻¹ *
        Q.u ^ (univ.filter fun i => v i ≠ 0).card := by
  let S := univ.filter fun i => v i ≠ 0
  let g (t : Fin m → Bool) := if ∀ i ∈ S, t i = true then (1:ℝ) else 0
  have h : MaskDerivative.mean g Q.u = Q.u ^ S.card := Tilt.supportSurvival Q.u S
  have he := maskFlag_square_mean p a b q ha hq Q hl hr g
  rw [h] at he
  simpa [g, S] using! he

end Delayed.Proof

end
end

section

/- Delayed.Proof.MaskFourier -/
/-!
# Fourier coefficients of the split mask

The hidden uniform shift kills a frequency precisely when it is nonzero
at some discarded site. Surviving coefficients carry the mass of the flag.
-/

open Nonadditivity
open scoped Matrix

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime]

noncomputable def maskFactor (p a b q : ℕ)
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) (v : Fin m → ZMod p) : ℂ :=
  if ∀ i, v i ≠ 0 → (Sum.isLeft ∘ f) i = true then (maskFlagMass p a b q f : ℂ) else 0

private theorem mask_site_character (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
    (y : Fin (a*p) ⊕ Fin (b*q)) (v : ZMod p) :
    (∑ x, if maskReport p a b q x = y then (maskWeight p a b q x : ℂ) *
      ZMod.stdAddChar (v * maskNoise p a b q x) else 0) =
    if v ≠ 0 → y.isLeft = true then (maskFlagProb p a b q y : ℂ) else 0 := by
  by_cases h : v ≠ 0 → y.isLeft = true
  · rw [if_pos h, ← maskFlagProb_report p a b q ha hq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : maskReport p a b q x = y
    · subst y
      cases x with
      | inl i => simp [maskNoise]
      | inr t =>
        have hv : v = 0 := by
          by_contra hv
          simpa [maskReport] using! h hv
        simp [hv]
    · simp [hx]
  · rw [if_neg h]
    push Not at h
    have orth : (∑ t : ZMod p, ZMod.stdAddChar (v * t)) = 0 := by
      simp_rw [mul_comm v]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), if_neg h.1, Nat.cast_zero]
    cases y with
    | inl i => simp at h
    | inr j =>
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [maskReport, reduceCtorEq, if_false, Finset.sum_const_zero, zero_add]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hij : i = j
      · simp only [maskNoise, maskWeight, hij, if_true, ← Finset.mul_sum, orth, mul_zero]
      · simp [hij]

private theorem mask_character (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) (v : Fin m → ZMod p) :
    (∑ k, if maskReport p a b q ∘ k = f then ((∏ i, maskWeight p a b q (k i) : ℝ) : ℂ) *
       ZMod.stdAddChar (∑ i, (maskNoise p a b q ∘ k) i * v i) else 0) =
      maskFactor p a b q f v := by
  simp_rw [word_character, Function.comp_apply, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [prod_sum_fiber (maskReport p a b q)
    (fun i x => (maskWeight p a b q x : ℂ) * ZMod.stdAddChar (v i * maskNoise p a b q x))]
  simp_rw [mask_site_character a b q ha hq]
  rw [Fintype.prod_ite_zero, ← Complex.ofReal_prod]
  unfold maskFactor maskFlagMass
  apply ite_congr
  · rfl
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem split_block_fourier {d : Type} [Fintype d] [DecidableEq d]
    (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (f : Fin m → Fin (a*p) ⊕ Fin (b*q)) (v : Fin m → ZMod p) :
    (∑ k, let R := ((splitMask p a b q ha hq U).kraus k).submatrix (Prod.mk f) id
          Rᴴ * W v * R) = maskFactor p a b q f v • W v := by
  let K := Fin m → Fin (a*p) ⊕ (Fin (b*q) × ZMod p)
  let ω (k : K) := ∏ i, maskWeight p a b q (k i)
  have hω (k : K) : 0 ≤ ω k := Finset.prod_nonneg (fun _ _ => maskWeight_nonneg _ _ _ _ _)
  have hs : ∑ k, ω k = 1 := by
    unfold ω
    rw [← Fintype.prod_sum]
    simp [maskWeight_sum p a b q ha hq]
  let w (k : K) := maskNoise p a b q ∘ k
  rw [← mask_character a b q ha hq]
  exact flagged_block_fourier ω hω hs (fun k => U (w k))
    (fun k => maskReport p a b q ∘ k) (W v)
    (fun k => ZMod.stdAddChar (∑ i, w k i * v i)) (fun k => hconj (w k) v) f

end Delayed.Proof

end

section

/- Delayed.Proof.WordBounds -/
/-!
# Entropy bounds for all words of a fixed length

Separate the last choice and treat it as part of the auxiliary channel
while resolving the prefix. The joint input remains unrestricted.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ζ ι ο κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- Apply the channel selected by each letter in tensor order. -/
noncomputable def wordChannel (T : ζ → KrausChannel ι ο κ) :
    (n : ℕ) → (Fin n → ζ) → KrausChannel (TensorChainIndex ι n)
      (TensorChainIndex ο n) (TensorChainIndex κ n)
  | 0, _ => emptyTensorChannel
  | n + 1, f => (wordChannel T n (Fin.init f)).tensor (T (f (Fin.last n)))

variable {A ξ : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ξ] [Nonempty ι]

theorem word_bound (E : KrausChannel A ο ξ) (T : ζ → KrausChannel ι ο κ)
    (α : ℝ≥0) (s : ℝ)
    (h : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z),
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ↔
        ∀ z ρ, s ≤ renyiBits α (((T z).tensor H).output ρ))
    (n : ℕ) {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) :
    (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => E) n).tensor H).output ρ)) ↔
      ∀ (f : Fin n → ζ) ρ, s ≤ renyiBits α (((wordChannel T n f).tensor H).output ρ) := by
  induction n generalizing X Y Z with
  | zero => exact ⟨fun hs _ => hs, fun hw => hw Fin.elim0⟩
  | succ n ih =>
    let P := tensorChain (fun _ => E) n
    refine (tensor_bound_assoc P E H α s).trans ?_
    refine (tensor_bound_swap P E H α s).trans ?_
    refine (h (P.tensor H)).trans ?_
    have last (z : ζ) := (tensor_bound_swap (T z) P H α s).trans (ih ((T z).tensor H))
    constructor
    · intro hs f
      exact (tensor_bound_assoc (wordChannel T n (Fin.init f)) (T (f (Fin.last n))) H α s).mpr
        ((last _).mp (hs (f (Fin.last n))) (Fin.init f))
    · intro hw z
      apply (last z).mpr
      intro f
      have hwf := hw (Fin.snoc f z)
      rw [wordChannel, Fin.init_snoc, Fin.snoc_last] at hwf
      exact (tensor_bound_assoc (wordChannel T n f) (T z) H α s).mp hwf

end Delayed.Proof

end

section

/- Delayed.Proof.WordTuple -/
/-!
# Word channels in tuple coordinates

The same tuple ordering on input, output and Kraus labels makes each
Kraus entry a product over letters. These coordinate changes act on the
whole state, including inputs entangled between two words.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.FreeBridge
open scoped NNReal

namespace Delayed.Proof

variable {ζ ι ο κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]
  (T : ζ → KrausChannel ι ο κ)

/-- Express a word in ordered tuple coordinates, including the empty tuple. -/
noncomputable def wordTuple (n : ℕ) (f : Fin n → ζ) :
    KrausChannel (Fin n → ι) (Fin n → ο) (Fin n → κ) :=
  ((wordChannel T n f).reindex (chainTupleEquiv ι n) (chainTupleEquiv ο n)).reindexKraus
    (chainTupleEquiv κ n)

omit [DecidableEq ο] in
theorem wordTuple_kraus (n : ℕ) (f : Fin n → ζ) (k : Fin n → κ) (x : Fin n → ο)
    (y : Fin n → ι) :
    (wordTuple T n f).kraus k x y = ∏ j, (T (f j)).kraus (k j) (x j) (y j) := by
  induction n with
  | zero => rw [Fin.prod_univ_zero]; rfl
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    exact congrArg (fun z : ℂ => z * (T (f (Fin.last n))).kraus
      (k (Fin.last n)) (x (Fin.last n)) (y (Fin.last n)))
      (ih (Fin.init f) (Fin.init k) (Fin.init x) (Fin.init y))

theorem wordTuple_output (n : ℕ) (f : Fin n → ζ) (ρ : DensityMatrix (TensorChainIndex ι n)) :
    (wordTuple T n f).output (ρ.reindex (chainTupleEquiv ι n)) =
      ((wordChannel T n f).output ρ).reindex (chainTupleEquiv ο n) := by
  rw [wordTuple, BlockBell.reindexKraus_output, reindex_output_eq]

theorem wordTuple_renyiBits (n : ℕ) (f : Fin n → ζ) (α : ℝ≥0)
    (ρ : DensityMatrix (TensorChainIndex ι n)) :
    renyiBits α ((wordTuple T n f).output (ρ.reindex (chainTupleEquiv ι n))) =
      renyiBits α ((wordChannel T n f).output ρ) := by
  rw [wordTuple_output, renyiBits_reindex]

variable {ω μ ν η : Type} [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν] [Fintype η]
  (i : ℕ) (f : Fin i → ζ) (S : ω → KrausChannel μ ν η) (j : ℕ) (g : Fin j → ω)

theorem wordTuple_tensor_output (ρ : DensityMatrix (TensorChainIndex ι i × TensorChainIndex μ j)) :
    ((wordTuple T i f).tensor (wordTuple S j g)).output
      (ρ.reindex ((chainTupleEquiv ι i).prodCongr (chainTupleEquiv μ j))) =
    (((wordChannel T i f).tensor (wordChannel S j g)).output ρ).reindex
      ((chainTupleEquiv ο i).prodCongr (chainTupleEquiv ν j)) := by
  let ei := (chainTupleEquiv ι i).prodCongr (chainTupleEquiv μ j)
  let eo := (chainTupleEquiv ο i).prodCongr (chainTupleEquiv ν j)
  let ek := (chainTupleEquiv κ i).prodCongr (chainTupleEquiv η j)
  let W := (wordChannel T i f).tensor (wordChannel S j g)
  change ((W.reindex ei eo).reindexKraus ek).output (ρ.reindex ei) = (W.output ρ).reindex eo
  rw [BlockBell.reindexKraus_output, reindex_output_eq]

theorem wordTuple_tensor_renyiBits (α : ℝ≥0)
    (ρ : DensityMatrix (TensorChainIndex ι i × TensorChainIndex μ j)) :
    renyiBits α (((wordTuple T i f).tensor (wordTuple S j g)).output
      (ρ.reindex ((chainTupleEquiv ι i).prodCongr (chainTupleEquiv μ j)))) =
    renyiBits α (((wordChannel T i f).tensor (wordChannel S j g)).output ρ) := by
  rw [wordTuple_tensor_output, renyiBits_reindex]

end Delayed.Proof

end

section

/- Delayed.Proof.WordHeisenberg -/
/-!
# Heisenberg action at fixed flags

Restricting the output rows to a given flag leaves one square matrix
per Kraus label. The action on product observables then factors, both
along a word and between words with different flag spaces.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.DeterministicCatalogue
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {ζ A V d κ : Type}

/-- Insert one observed flag per letter alongside the data tuple. -/
def wordFlag {n : ℕ} (a : Fin n → A) (x : Fin n → d) (i : Fin n) : A × d :=
  (a i, x i)

variable [Fintype κ]

private theorem blockTensor_sum {n : ℕ} (R : Fin n → κ → Matrix d d ℂ) :
    (∑ k : Fin n → κ, Moment.blockTensor fun i => R i (k i)) =
      Moment.blockTensor (fun i => ∑ l, R i l) := by
  ext x y : 1
  simp only [Moment.blockTensor, Matrix.sum_apply, Matrix.of_apply, Fintype.prod_sum]

variable [Fintype d] [DecidableEq d]

theorem word_heisenberg [Fintype A] (T : ζ → KrausChannel d (A × d) κ)
    (W : ζ → V → Matrix d d ℂ) (c : ζ → A → V → ℂ)
    (h : ∀ z a v, (∑ k, let R := ((T z).kraus k).submatrix (Prod.mk a) id
      Rᴴ * W z v * R) = c z a v • W z v)
    (n : ℕ) (f : Fin n → ζ) (a : Fin n → A) (v : Fin n → V) :
    (∑ k, let R := ((wordTuple T n f).kraus k).submatrix (wordFlag a) id
      Rᴴ * Moment.blockTensor (fun i => W (f i) (v i)) * R) =
    (∏ i, c (f i) (a i) (v i)) • Moment.blockTensor (fun i => W (f i) (v i)) := by
  let R (i : Fin n) (k : κ) := ((T (f i)).kraus k).submatrix (Prod.mk (a i)) id
  let X (i : Fin n) := W (f i) (v i)
  have block (k : Fin n → κ) :
      ((wordTuple T n f).kraus k).submatrix (wordFlag a) id =
        Moment.blockTensor (fun i => R i (k i)) := by
    ext x y : 1
    exact wordTuple_kraus T n f k (wordFlag a x) y
  have local_action (i : Fin n) :
      (∑ k, (R i k)ᴴ * X i * R i k) = c (f i) (a i) (v i) • X i :=
    h (f i) (a i) (v i)
  simp only [block, tensor_adjoint, BlockWeyl.tensor_mul]
  rw [blockTensor_sum (fun i k => (R i k)ᴴ * X i * R i k)]
  simp_rw [local_action]
  exact tensor_scaled _ _

variable {μ ο ν η : Type} [Fintype μ] [DecidableEq μ] [Fintype ο] [Fintype ν] [Fintype η]

omit [Fintype d] [DecidableEq d] [Fintype μ] [DecidableEq μ] in
private theorem kronecker_sum (P : κ → Matrix d d ℂ) (Q : η → Matrix μ μ ℂ) :
    (∑ k : κ × η, P k.1 ⊗ₖ Q k.2) = (∑ k, P k) ⊗ₖ (∑ l, Q l) := by
  rw [Fintype.sum_prod_type]
  ext x y : 1
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem tensor_heisenberg (T : KrausChannel d ο κ) (S : KrausChannel μ ν η)
    (e : d → ο) (g : μ → ν) (X : Matrix d d ℂ) (Y : Matrix μ μ ℂ) {c b : ℂ}
    (hT : (∑ k, let R := (T.kraus k).submatrix e id
      Rᴴ * X * R) = c • X)
    (hS : (∑ k, let R := (S.kraus k).submatrix g id
      Rᴴ * Y * R) = b • Y) :
    (∑ k, let R := ((T.tensor S).kraus k).submatrix (Prod.map e g) id
      Rᴴ * (X ⊗ₖ Y) * R) = (c * b) • (X ⊗ₖ Y) := by
  let R (k : κ) := (T.kraus k).submatrix e id
  let L (l : η) := (S.kraus l).submatrix g id
  have block (k : κ × η) :
      ((T.tensor S).kraus k).submatrix (Prod.map e g) id = R k.1 ⊗ₖ L k.2 := rfl
  simp only [block, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [kronecker_sum (fun k => (R k)ᴴ * X * R k) (fun l => (L l)ᴴ * Y * L l),
    hT, hS, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

end Delayed.Proof

end

section

/- Delayed.Proof.WordSparse -/
/-!
# A single reported flag per Kraus operator

The flag inclusion in a word acts coordinatewise. In a pair of words
it acts independently on the two data registers.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Finset
open scoped Matrix Kronecker
namespace Delayed.Proof

variable {A B d μ o u κ η ζ : Type} [Fintype d] [DecidableEq d] [Fintype κ]

theorem attach_sparse [Fintype A] [DecidableEq A] (T : KrausChannel d d κ) (flag : κ → A)
    (k : κ) : ∃ a, ∀ b, b ≠ a → ∀ x y, (Flagged.attach T flag).kraus k (b,x) y = 0 := by
  refine ⟨flag k, fun b h x y => ?_⟩
  simp [Flagged.attach, Matrix.mul_apply, Matrix.conjTranspose_apply, selector, h]

theorem word_sparse [Fintype A] (T : ζ → KrausChannel d (A × d) κ)
    (h : ∀ z k, ∃ a, ∀ b, b ≠ a → ∀ x y, (T z).kraus k (b,x) y = 0)
    (n : ℕ) (f : Fin n → ζ) (k : Fin n → κ) :
    ∃ a, ∀ b, b ≠ a → ∀ x y, (wordTuple T n f).kraus k (wordFlag b x) y = 0 := by
  choose a ha using fun i => h (f i) (k i)
  refine ⟨a, fun b ne x y => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  rw [wordTuple_kraus]
  exact prod_eq_zero (mem_univ i) (ha i (b i) hi (x i) (y i))

variable [Fintype μ] [DecidableEq μ] [Fintype o] [Fintype u] [Fintype η]

theorem tensor_sparse (T : KrausChannel d o κ) (S : KrausChannel μ u η)
    (e : A → d → o) (g : B → μ → u)
    (h : ∀ k, ∃ a, ∀ b, b ≠ a → ∀ x y, T.kraus k (e b x) y = 0)
    (l : ∀ k, ∃ a, ∀ b, b ≠ a → ∀ x y, S.kraus k (g b x) y = 0)
    (k : κ × η) :
    ∃ a : A × B, ∀ b : A × B, b ≠ a → ∀ x y,
      (T.tensor S).kraus k (Prod.map (e b.1) (g b.2) x) y = 0 := by
  obtain ⟨a, ha⟩ := h k.1
  obtain ⟨b, hb⟩ := l k.2
  refine ⟨(a,b), fun c ne x y => ?_⟩
  change T.kraus k.1 (e c.1 x.1) y.1 * S.kraus k.2 (g c.2 x.2) y.2 = 0
  by_cases hc : c.1 = a
  · rw [hb _ (fun hh => ne (Prod.ext hc hh)), mul_zero]
  · rw [ha _ hc, zero_mul]

/-- Pair the data and flags in matching tuple positions. -/
def wordFlagEquiv (A d : Type) (n : ℕ) :
    ((Fin n → A) × (Fin n → d)) ≃ (Fin n → A × d) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => d)).symm

def jointFlagEquiv (A d B μ : Type) (i j : ℕ) :
    (((Fin i → A) × (Fin j → B)) × ((Fin i → d) × (Fin j → μ))) ≃
      ((Fin i → A × d) × (Fin j → B × μ)) where
  toFun r := (wordFlag r.1.1 r.2.1, wordFlag r.1.2 r.2.2)
  invFun r := ((fun k => (r.1 k).1, fun k => (r.2 k).1),
    (fun k => (r.1 k).2, fun k => (r.2 k).2))
  left_inv _ := rfl
  right_inv _ := rfl

end Delayed.Proof

end

section

/- Delayed.Proof.FactorMass -/
/-!
# Flag support and Fourier weight

Both channels have a single reported flag per Kraus operator. The sum of
the squared mask multipliers uses the tilted survival probability.
-/

open Nonadditivity

namespace Delayed.Proof

theorem mask_factor_sum (p a b q : ℕ) [Fact p.Prime] (ha : 0 < a) (hq : 0 < q)
    (Q : QualitativeParameters.Bounds p) (hl : Q.l = (a:ℝ)/(a+(b:ℝ))) (hr : (q:ℝ) = Q.root)
    {m : ℕ} (v : Fin m → ZMod p) :
    (∑ f, Complex.normSq (maskFactor p a b q f v)) =
      ((((a:ℝ)+b)*q)^m)⁻¹ * ((1 + Q.k * Q.u^2)^m)⁻¹ *
        Q.u ^ (Finset.univ.filter fun i => v i ≠ 0).card := by
  rw [← maskFlag_collision p a b q ha hq Q hl hr v]
  apply Finset.sum_congr rfl
  intro f _
  rw [maskFactor, apply_ite Complex.normSq]
  apply ite_congr
  · rfl
  · intro _
    rw [Complex.normSq_ofReal, sq]
  · exact fun _ => map_zero _

variable {p m : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

theorem split_sparse (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (k : Fin m → Fin (a*p) ⊕ (Fin (b*q) × ZMod p)) :
    ∃ s, ∀ t, t ≠ s → ∀ x y, (splitMask p a b q ha hq U).kraus k (t,x) y = 0 := by
  unfold splitMask Flagged.independentChannel Flagged.channel
  exact attach_sparse _ _ k

theorem partner_sparse [Nonempty d] {q : ℕ} (hq : 0 < q)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (k : (Fin m → (ZMod p)ˣ) × (Fin m → Fin q)) :
    ∃ s, ∀ t, t ≠ s → ∀ x y, (Dilation.partner hq U).kraus k (t,x) y = 0 := by
  unfold Dilation.partner SubsetCapacity.pairChannel Flagged.channel
  exact attach_sparse _ _ k

end Delayed.Proof

end

section

/- Delayed.Proof.TraceCoordinates -/
/-!
# Trace coordinates for subnormalized blocks

We use the basis argument of MaskedPurity.parseval before normalizing
the conditional states. This also handles flags with zero mass.
-/

set_option autoImplicit false
open scoped Matrix ComplexConjugate
namespace Delayed.Proof

variable {d V : Type} [Fintype d] [Nonempty d] [Fintype V] [DecidableEq V]
    (W : V → Matrix d d ℂ) (card : Fintype.card V = Fintype.card d ^ 2)
    (orth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)

include card orth in
theorem trace_expansion (M : Matrix d d ℂ) :
    (Fintype.card d : ℂ) • M = ∑ i, (M * W i).trace • (W i)ᴴ := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coord (c : V → ℂ) (i : V) : ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, orth, smul_eq_mul, mul_ite, D, mul_comm]
  have li : LinearIndependent ℂ (fun i => (W i)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have h := coord c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  have dim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using! card
  letI : Nonempty V := Fintype.card_pos_iff.mp (by rw [card]; exact pow_pos Fintype.card_pos _)
  let B := basisOfLinearIndependentOfCardEqFinrank li dim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c := fun i => B.repr M i
  have hsum : ∑ i, c i • (W i)ᴴ = M := by simpa [hB, c] using! B.sum_repr M
  have hc (i : V) : (M * W i).trace = D * c i := by rw [← coord, hsum]
  simp_rw [hc, mul_smul]
  rw [← Finset.smul_sum, hsum]

include card orth in
theorem trace_coordinates_ext {M N : Matrix d d ℂ}
    (h : ∀ i, (M * W i).trace = (N * W i).trace) : M = N := by
  have hd : (Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (smul_right_injective _ hd)
  dsimp only
  rw [trace_expansion W card orth, trace_expansion W card orth]
  simp_rw [h]

include card orth in
theorem matrix_parseval (M : Matrix d d ℂ) (herm : M.IsHermitian) :
    (Fintype.card d : ℂ) * (M * M).trace =
      ∑ i, (Complex.normSq (M * W i).trace : ℂ) := by
  have adj (i : V) : (M * (W i)ᴴ).trace = conj (M * W i).trace := by
    change _ = star _
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, herm.eq]
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, trace_expansion W card orth M]
  simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, adj, Complex.mul_conj]

end Delayed.Proof

end

section

/- Delayed.Proof.FlagCoordinates -/
/-!
# Trace and purity of a channel with a reported flag

Each Kraus operator has a single flag. Fourier analysis can thus be
applied separately to each diagonal block of the joint output.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Finset
open scoped Matrix ComplexOrder

namespace Delayed.Proof

variable {d o κ F V : Type} [Fintype d] [DecidableEq d] [Fintype o] [DecidableEq o]
    [Fintype κ] [Fintype F] [Fintype V] [DecidableEq V]

theorem flag_trace (T : KrausChannel d o κ) (e : d → o) (W : Matrix d d ℂ) (c : ℂ)
    (h : (∑ k, let R := (T.kraus k).submatrix e id; Rᴴ * W * R) = c • W)
    (ρ : DensityMatrix d) :
    (((T.output ρ).matrix.submatrix e e) * W).trace = c * (ρ.matrix * W).trace := by
  let R k := (T.kraus k).submatrix e id
  have block : (T.output ρ).matrix.submatrix e e = ∑ k, R k * ρ.matrix * (R k)ᴴ := by
    ext x y
    simp only [KrausChannel.output_matrix, KrausChannel.map, R, Matrix.submatrix_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]
  have cyc (k : κ) :
      (R k * ρ.matrix * (R k)ᴴ * W).trace = (ρ.matrix * ((R k)ᴴ * W * R k)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (R k)]
    simp only [Matrix.mul_assoc]
  rw [block, Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [cyc]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, show (∑ k, (R k)ᴴ * W * R k) = _ from h,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

omit [Fintype F] in
theorem flag_off (T : KrausChannel d o κ) (e : F → d → o)
    (sparse : ∀ k, ∃ a, ∀ b, b ≠ a → ∀ x y, T.kraus k (e b x) y = 0)
    (ρ : DensityMatrix d) (a b : F) (ne : a ≠ b) (x y : d) :
    (T.output ρ).matrix (e a x) (e b y) = 0 := by
  rw [KrausChannel.output_matrix, KrausChannel.map, Matrix.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  obtain ⟨c, hc⟩ := sparse k
  by_cases he : a = c
  · subst c
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hc b ne.symm]
  · simp [Matrix.mul_apply, hc a he]

variable [Nonempty d]

omit [DecidableEq d] in
theorem flag_purity (σ : DensityMatrix o) (e : F × d ≃ o)
    (off : ∀ a b, a ≠ b → ∀ x y, σ.matrix (e (a,x)) (e (b,y)) = 0)
    (W : V → Matrix d d ℂ) (card : Fintype.card V = Fintype.card d ^ 2)
    (orth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0) :
    (Fintype.card d : ℝ) * σ.purity =
      ∑ a, ∑ v, Complex.normSq (σ.matrix.submatrix (fun x => e (a,x)) (fun x => e (a,x)) * W v).trace := by
  classical
  let M a := σ.matrix.submatrix (fun x => e (a,x)) (fun x => e (a,x))
  have sq : (σ.matrix * σ.matrix).trace = ∑ a, (M a * M a).trace := by
    rw [Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rw [sum_eq_single a]
    · rfl
    · intro b _ h
      simp [off a b h.symm]
    · simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← σ.trace_square_eq_purity, sq, mul_sum,
    Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_sum]
  exact matrix_parseval W card orth (M a) (σ.positive.isHermitian.submatrix _)

end Delayed.Proof

end

section

/- Delayed.Proof.PhaseExpansion -/
/-!
# Fourier expansion of a Choi entry

In a matrix unit the two Kraus entries have the same amplitude and
opposite phase signs. Grouping by phase difference leaves a sum of
squared amplitudes at each frequency.
-/

open Nonadditivity.Channels

namespace Delayed.Proof

variable {p : ℕ} [Fact p.Prime]

private theorem star_character (z : ZMod p) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem phase_expansion {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]
    (T : (ZMod p)ˣ → KrausChannel ι ο κ) (c : κ → ℂ)
    (hc : ∀ k, c k * star (c k) ∈ rationalEntries)
    (φ : κ → ο → ι → ZMod p) (active : κ → ο → ι → Bool)
    (h : ∀ r k a i, (T r).kraus k a i =
      if active k a i then c k * ZMod.stdAddChar ((r : ZMod p) * φ k a i) else 0)
    (i j : ι) (a b : ο) :
    ∃ d : ZMod p → ℂ, (∀ k, d k ∈ rationalEntries) ∧
      ∀ r, (T r).map (Matrix.single i j 1) a b =
        ∑ k, d k * ZMod.stdAddChar ((r : ZMod p) * k) := by
  let freq (k : κ) := φ k a i - φ k b j
  let weight (k : κ) := if active k a i ∧ active k b j then c k * star (c k) else 0
  refine ⟨fun t => ∑ k, if freq k = t then weight k else 0, ?_, ?_⟩
  · intro t
    apply rationalEntries.sum_mem
    intro k _
    unfold weight
    split_ifs <;> first | exact hc k | exact rationalEntries.zero_mem
  · intro r
    rw [KrausChannel.map, Matrix.sum_apply]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply, h, h]
      conv_rhs => simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases ha : active k a i
      · by_cases hb : active k b j
        · unfold weight freq
          rw [if_pos ha, if_pos hb, if_pos (And.intro ha hb), star_mul, star_character,
            mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
        · simp [weight, hb]
      · simp [weight, ha]
    · intro l _ hlj
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hlj, zero_mul]

end Delayed.Proof

end

section

/- Delayed.Proof.FlaggedPhase -/
/-!
# Phase expansion for a channel with classical flags

Attaching a flag restricts each Kraus operator to its reported block.
The squared amplitude on that block is the sampling probability.
-/

open Nonadditivity Nonadditivity.Channels

namespace Delayed.Proof

variable {p : ℕ} [Fact p.Prime] {d F K : Type}
  [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]

theorem flagged_phase_expansion (ω : K → ℝ) (hω : ∀ k, 0 ≤ ω k) (hs : ∑ k, ω k = 1)
    (hq : ∀ k, (ω k : ℂ) ∈ rationalEntries)
    (U : (ZMod p)ˣ → K → unitary (Matrix d d ℂ)) (flag : K → F)
    (φ : K → d → d → ZMod p) (active : K → d → d → Bool)
    (h : ∀ r k a i, (U r k : Matrix d d ℂ) a i =
      if active k a i then ZMod.stdAddChar ((r : ZMod p) * φ k a i) else 0)
    (i j : d) (a b : F × d) :
    ∃ c : ZMod p → ℂ, (∀ k, c k ∈ rationalEntries) ∧
      ∀ r, (Flagged.channel ω hω hs (U r) flag).map (Matrix.single i j 1) a b =
        ∑ k, c k * ZMod.stdAddChar ((r : ZMod p) * k) := by
  refine phase_expansion (fun r => Flagged.channel ω hω hs (U r) flag)
    (fun k => (Real.sqrt (ω k) : ℂ)) ?_ (fun k y => φ k y.2)
    (fun k y l => if y.1 = flag k then active k y.2 l else false) ?_ i j a b
  · intro k
    simpa [← Complex.ofReal_mul, Real.mul_self_sqrt (hω k)] using! hq k
  · rintro r k ⟨z, x⟩ l
    by_cases hz : z = flag k
    · subst z
      simp only [Flagged.channel, Flagged.attach, Matrix.mul_apply]
      rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
      · by_cases hx : active k x l <;>
          simp [KrausChannel.randomUnitary, Matrix.conjTranspose_apply, selector, h, hx]
      · intro y _ hy
        simp [Matrix.conjTranspose_apply, selector, Ne.symm hy]
    · simp [Flagged.channel, Flagged.attach, Matrix.mul_apply, Matrix.conjTranspose_apply,
        selector, hz]

end Delayed.Proof

end

section

/- Delayed.Proof.MaskCoordinates -/
/-!
# The conditional output of a split mask word

Flatten all reported sublabels in the same order as the Weyl labels.
Trace coordinates then identify each physical block with the conditional
mask state, multiplied by its flag probability.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.PhysicalSprinkling
open Nonadditivity.DeterministicCatalogue Nonadditivity.BlockCoordinates Finset
open scoped Matrix
namespace Delayed.Proof

def flagBlocks (A : Type) (n m : ℕ) : (Fin (n*m) → A) ≃ (Fin n → Fin m → A) where
  toFun f j i := f (finProdFinEquiv (j,i))
  invFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv f := funext (fun k => congrArg f (finProdFinEquiv.apply_symm_apply k))
  right_inv f := by ext j i; simp

variable {p m n : ℕ} [Fact p.Prime] (a b q : ℕ)
local notation "Tag" => Fin (a*p) ⊕ Fin (b*q)

theorem mask_factor_blocks (f : Fin (n*m) → Tag) (v : Fin (n*m) → ZMod p) :
    (∏ j, maskFactor p a b q (flagBlocks _ n m f j) (blocks n m v j)) =
      maskFactor p a b q f v := by
  have eq : (∀ j i, blocks n m v j i ≠ 0 → (flagBlocks _ n m f j i).isLeft = true) ↔
      (∀ k, v k ≠ 0 → (f k).isLeft = true) := by
    constructor
    · intro h k
      obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact h j i
    · exact fun h j i => h (finProdFinEquiv (j,i))
  have mass : (∏ j, maskFlagMass p a b q (flagBlocks _ n m f j)) = maskFlagMass p a b q f := by
    unfold maskFlagMass
    rw [← finProdFinEquiv.prod_comp (fun i => maskFlagProb p a b q (f i)), Fintype.prod_prod_type]
    rfl
  simp only [maskFactor, Function.comp_apply]
  by_cases h : ∀ k, v k ≠ 0 → (f k).isLeft = true
  · rw [if_pos h, ← mass, Complex.ofReal_prod]
    exact prod_congr rfl fun j _ => if_pos (eq.mpr h j)
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := not_forall.mp (mt eq.mp h)
    exact prod_eq_zero (mem_univ j) (if_neg hj)

variable {d ζ : Type} [Fintype d] [DecidableEq d] [Nonempty d] (ha : 0 < a) (hq : 0 < q)

theorem mask_coordinates (S : ζ → System p m d) (z : Fin n → ζ) (ρ : DensityMatrix (Fin n → d))
    (f : Fin (n*m) → Tag) :
    let T := fun r => splitMask p a b q ha hq (S r).U
    let e := wordFlag (d := d) (flagBlocks _ n m f)
    let P := productSystem (fun j => S (z j))
    ((wordTuple T n z).output ρ).matrix.submatrix e e =
      (maskFlagMass p a b q f : ℂ) • (state P ρ (Sum.isLeft ∘ f)).matrix := by
  intro T e P
  apply trace_coordinates_ext P.W P.card P.orth
  intro v
  have hh := word_heisenberg T (fun r => (S r).W) (fun _ => maskFactor p a b q)
    (fun r => split_block_fourier a b q ha hq _ _ (S r).conj) n z
    (flagBlocks _ n m f) (blocks n m v)
  rw [flag_trace (wordTuple T n z) e (P.W v) _ hh, mask_factor_blocks,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  unfold state
  rw [Channels.KrausChannel.output_matrix, MaskAction.conditional_coefficient P.U P.W P.conj]
  unfold maskFactor
  split <;> simp

end Delayed.Proof

end

section

/- Delayed.Proof.MaskPhase -/
/-!
# Phases of the two flagged channels

The split mask multiplies rational sampling probabilities. The partner
uses a uniform law on multiplier and interval words. Its conjugate
displacements reverse the phase and preserve the support.
-/

open Nonadditivity

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

theorem split_phase_expansion (a b q : ℕ) (ha : 0 < a) (hq : 0 < q)
    (U : (ZMod p)ˣ → (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (φ : (Fin m → ZMod p) → d → d → ZMod p)
    (active : (Fin m → ZMod p) → d → d → Bool)
    (h : ∀ r k a i, (U r k : Matrix d d ℂ) a i =
      if active k a i then ZMod.stdAddChar ((r : ZMod p) * φ k a i) else 0)
    (i j : d) (x y : (Fin m → Fin (a * p) ⊕ Fin (b * q)) × d) :
    ∃ c : ZMod p → ℂ, (∀ k, c k ∈ rationalEntries) ∧
      ∀ r, (splitMask p a b q ha hq (U r)).map (Matrix.single i j 1) x y =
        ∑ k, c k * ZMod.stdAddChar ((r : ZMod p) * k) := by
  let K := Fin m → Fin (a * p) ⊕ (Fin (b * q) × ZMod p)
  let ω (k : K) := ∏ l, maskWeight p a b q (k l)
  have hω (k : K) : 0 ≤ ω k := Finset.prod_nonneg (fun _ _ => maskWeight_nonneg _ _ _ _ _)
  have hs : ∑ k, ω k = 1 := by
    unfold ω
    rw [← Fintype.prod_sum]
    simp [maskWeight_sum p a b q ha hq]
  let w (k : K) := maskNoise p a b q ∘ k
  refine flagged_phase_expansion ω hω hs ?_ (fun r k => U r (w k))
    (fun k => maskReport p a b q ∘ k) (fun k => φ (w k)) (fun k => active (w k))
    (fun r k => h r (w k)) i j x y
  intro k
  rw [show ω k = ∏ l, maskWeight p a b q (k l) from rfl, Complex.ofReal_prod]
  exact rationalEntries.prod_mem (fun _ _ => maskWeight_rational _ _ _ _ _)

theorem partner_phase_expansion {l : ℕ} [Nonempty d] (hl : 0 < l)
    (U : (ZMod p)ˣ → (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (φ : (Fin m → ZMod p) → d → d → ZMod p)
    (active : (Fin m → ZMod p) → d → d → Bool)
    (h : ∀ r k a i, (U r k : Matrix d d ℂ) a i =
      if active k a i then ZMod.stdAddChar ((r : ZMod p) * φ k a i) else 0)
    (i j : d) (x y : (Fin m → (ZMod p)ˣ) × d) :
    ∃ c : ZMod p → ℂ, (∀ k, c k ∈ rationalEntries) ∧
      ∀ r, (Dilation.partner hl (U r)).map (Matrix.single i j 1) x y =
        ∑ k, c k * ZMod.stdAddChar ((r : ZMod p) * k) := by
  letI : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let K := (Fin m → (ZMod p)ˣ) × (Fin m → Fin l)
  let w (k : K) := Dilation.word k.1 k.2
  refine flagged_phase_expansion (SubsetCapacity.prob K)
    (fun _ => by unfold SubsetCapacity.prob; positivity) (SubsetCapacity.prob_sum K) ?_
    (fun r k => BellOutput.conjugateUnitary (U r (w k))) Prod.fst
    (fun k a t => -φ (w k) a t) (fun k => active (w k)) ?_ i j x y
  · intro k
    simpa [SubsetCapacity.prob] using! rationalEntries.algebraMap_mem (Fintype.card K : ℚ)⁻¹
  · intro r k a t
    change star ((U r (w k) : Matrix d d ℂ) a t) = _
    rw [h]
    by_cases ht : active (w k) a t
    · rw [if_pos ht, if_pos ht, Weyl.char_star, mul_neg]
    · rw [if_neg ht, if_neg ht, star_zero]

end Delayed.Proof

end

section

/- Delayed.Proof.MaskSize -/
/-!
# The entropy targets and register costs of the split channels

We use targets per coordinate. Their sum cancels the correction A.
A common constant controls the four registers after rationalization
and both signed targets at every positive width.
-/

set_option autoImplicit false
open Nonadditivity

namespace Delayed.Proof

noncomputable def maskTarget (p a b q : ℕ) (A : ℝ) : ℝ :=
  Scalar.log2 p / 2 + Scalar.log2 (((a + b)*q : ℕ) : ℝ) + A

noncomputable def partnerTarget (p : ℕ) (A : ℝ) : ℝ :=
  Scalar.log2 p / 2 + Scalar.log2 ((p - 1 : ℕ) : ℝ) - A

theorem difference_log (p a b q m : ℕ) (A : ℝ) (hp : 1 < p) (ha : 0 < a) (hq : 0 < q) :
    Scalar.log2 ((p ^ m * ((a + b) * q) ^ m * (p - 1) ^ m : ℕ) : ℝ) =
      m * maskTarget p a b q A + m * partnerTarget p A := by
  have h : 0 < p - 1 := Nat.sub_pos_of_lt hp
  unfold maskTarget partnerTarget Scalar.log2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  ring

theorem mask_size (p a b q : ℕ) [Fact p.Prime] (X Y : ℝ) :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∀ d : Type, ∀ [Fintype d], Fintype.card d = p ^ (m/2) →
      p * Fintype.card d ≤ 2^(C*m) ∧
      Fintype.card ((Fin m → Fin (a*p) ⊕ Fin (b*q)) × d) ≤ 2^(C*m) ∧
      Fintype.card ((Fin m → (ZMod p)ˣ) × d) ≤ 2^(C*m) ∧
      |(m : ℝ)*X| ≤ (C : ℝ)*m ∧ |(m : ℝ)*Y| ≤ (C : ℝ)*m := by
  obtain ⟨c, hc⟩ := exists_nat_ge (max |X| |Y|)
  let C := max c ((a*p+b*q+p)*p)
  refine ⟨C, ?_⟩
  intro m hm d _ hd
  have hp := (Fact.out : p.Prime).pos
  have hcard : Fintype.card d ≤ p^m := hd.le.trans (Nat.pow_le_pow_right hp (Nat.div_le_self m 2))
  have cost (z : ℕ) (hz : z ≤ a*p+b*q+p) : z^m * Fintype.card d ≤ 2^(C*m) := by
    apply (Nat.mul_le_mul_left (z^m) hcard).trans
    rw [← mul_pow, pow_mul]
    exact Nat.pow_le_pow_left (((Nat.mul_le_mul_right p hz).trans (le_max_right c _)).trans
      (Nat.lt_two_pow_self (n := C)).le) _
  have ht : max |X| |Y| ≤ (C : ℝ) :=
    hc.trans (Nat.cast_le.mpr (le_max_left _ _))
  have bound (v : ℝ) (hv : |v| ≤ max |X| |Y|) : |(m : ℝ)*v| ≤ (C : ℝ)*m := by
    rw [abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv.trans ht) (Nat.cast_nonneg m)
  refine ⟨?_, ?_, ?_, bound X (le_max_left _ _), bound Y (le_max_right _ _)⟩
  · exact (Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' p)).trans (cost p (by omega))
  · simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
      using cost (a*p+b*q) (by omega)
  · simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_units, ZMod.card, Fintype.card_fin]
      using cost (p-1) (by omega)

end Delayed.Proof

end

section

/- Delayed.Proof.MaskRank -/
/-!
# The log-rank witness for the split mask and dilation pair

The mask flag determines which coordinates require only an interval
index. The other coordinates use a field element. This gives the
claimed paired entropy bound without diagonalizing the output.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.BellOutput
open scoped Matrix

namespace Delayed.Proof

theorem mask_rank {p m : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (a b q : ℕ) (ha : 0 < a) (hq : 0 < q) (A : ℝ)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (ph : (Fin m → ZMod p) → (Fin m → ZMod p) → ℂ)
    (h₀ : (U 0 : Matrix d d ℂ) = 1)
    (hm : ∀ u v, (U u : Matrix d d ℂ) * (U v : Matrix d d ℂ) =
      ph u v • (U (u+v) : Matrix d d ℂ))
    (hadj : ∀ u, (U u : Matrix d d ℂ)ᴴ = (U (-u) : Matrix d d ℂ)) :
    renyiBits 0 (((splitMask p a b q ha hq U).tensor (Dilation.partner hq U)).output bellState)
      ≤ m * maskTarget p a b q A + m * partnerTarget p A := by
  letI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  rw [← difference_log p a b q m A (Fact.out : p.Prime).one_lt ha hq,
    ← differenceReadout_card]
  have H := bell_support
    (K := Fin m → Fin (a*p) ⊕ (Fin (b*q) × ZMod p))
    (L := (Fin m → (ZMod p)ˣ) × (Fin m → Fin q))
    (F := Fin m → Fin (a*p) ⊕ Fin (b*q))
    (D := Fin m → (ZMod p)ˣ)
    U ph h₀ hm hadj
    (fun k => ∏ i, maskWeight p a b q (k i))
    (fun k => Finset.prod_nonneg fun i _ => maskWeight_nonneg p a b q (k i))
    (by rw [← Fintype.prod_sum]; simp [maskWeight_sum p a b q ha hq])
    (fun k => maskNoise p a b q ∘ k) (fun k => maskReport p a b q ∘ k)
    (SubsetCapacity.prob ((Fin m → (ZMod p)ˣ) × (Fin m → Fin q)))
    (fun _ => by unfold SubsetCapacity.prob; positivity) (SubsetCapacity.prob_sum _)
    (fun l => Dilation.word l.1 l.2) Prod.fst
    (differenceReadout (m := m) p a b q) (differenceReadout_cover p a b q)
  dsimp only [splitMask, Flagged.independentChannel, Dilation.partner, SubsetCapacity.pairChannel]
  dsimp only at H
  exact H

end Delayed.Proof

end

section

/- Delayed.Proof.ScaledPhase -/
/-!
# Weyl matrices with a common shift and scaled phases

All nonzero scalar multiples of an alternating form have the same
isotropic subspace and complement. We use this splitting and the same
computational basis for every scale. Scaling the noise label together
with the form leaves its displacement vector unchanged.
-/

noncomputable section
namespace Delayed.Proof

open Nonadditivity
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]

variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)

include ha in
theorem scaled_alt (r : (ZMod p)ˣ) : ((r : ZMod p) • B).IsAlt := by
  intro x
  change (r : ZMod p) * B x x = 0
  rw [ha x, mul_zero]

include hn in
theorem scaled_nondegenerate (r : (ZMod p)ˣ) :
    ((r : ZMod p) • B).Nondegenerate := by
  constructor
  · intro x hx
    exact hn.1 x fun y =>
      (mul_eq_zero.mp (show (r : ZMod p) * B x y = 0 from hx y)).resolve_left r.ne_zero
  · intro y hy
    exact hn.2 y fun x =>
      (mul_eq_zero.mp (show (r : ZMod p) * B x y = 0 from hy x)).resolve_left r.ne_zero

/-- Scaling both arguments of the dual-coordinate construction cancels. -/
theorem scaled_dual (r : (ZMod p)ˣ) (y : Fin m → ZMod p) :
    DualMask.dual ((r : ZMod p) • B) (scaled_nondegenerate B hn r) ((r : ZMod p) • y) =
      DualMask.dual B hn y := by
  apply sub_eq_zero.mp
  apply (scaled_nondegenerate B hn r).1
  intro v
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, DualMask.pairing]
  change (∑ i, ((r : ZMod p) • y) i * v i) = (r : ZMod p) * B (DualMask.dual B hn y) v
  rw [DualMask.pairing, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

section Displacements

variable {d : Type} [Fintype d] [DecidableEq d]
  (X : ∀ r : (ZMod p)ˣ, CoreTensor.Representation ((r : ZMod p) • B) d)

/-- The displacement for the scaled noise label, in the Heisenberg convention
of `DualMask.displacement`. -/
def scaledPhase (r : (ZMod p)ˣ) (y : Fin m → ZMod p) : unitary (Matrix d d ℂ) :=
  DualMask.displacement ((r : ZMod p) • B) (scaled_alt B ha r)
    (scaled_nondegenerate B hn r) (X r) ((r : ZMod p) • y)

theorem scaledPhase_matrix (r : (ZMod p)ˣ) (y : Fin m → ZMod p) :
    (scaledPhase B ha hn X r y : Matrix d d ℂ) = (X r).W (-DualMask.dual B hn y) := by
  change (X r).W (-DualMask.dual _ (scaled_nondegenerate B hn r) ((r : ZMod p) • y)) = _
  rw [scaled_dual]

theorem scaledPhase_zero (r : (ZMod p)ˣ) : scaledPhase B ha hn X r 0 = 1 := by
  apply Subtype.ext
  change (scaledPhase B ha hn X r 0 : Matrix d d ℂ) = 1
  rw [scaledPhase_matrix, map_zero, neg_zero, (X r).zero]

theorem scaledPhase_mul (r : (ZMod p)ˣ) (y z : Fin m → ZMod p) :
    (scaledPhase B ha hn X r y : Matrix d d ℂ) * (scaledPhase B ha hn X r z : Matrix d d ℂ) =
      ZMod.stdAddChar (((r : ZMod p) • B) (-DualMask.dual B hn y) (-DualMask.dual B hn z) / 2) •
        (scaledPhase B ha hn X r (y + z) : Matrix d d ℂ) := by
  simp only [scaledPhase_matrix, (X r).mul, map_add, neg_add]

theorem scaledPhase_projective (r : (ZMod p)ˣ) (y z : Fin m → ZMod p) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧
      (scaledPhase B ha hn X r y : Matrix d d ℂ) * (scaledPhase B ha hn X r z : Matrix d d ℂ) =
        c • (scaledPhase B ha hn X r (y + z) : Matrix d d ℂ) := by
  refine ⟨_, ?_, scaledPhase_mul B ha hn X r y z⟩
  rw [ZMod.stdAddChar_apply]
  exact Circle.normSq_coe _

theorem scaledPhase_adjoint (r : (ZMod p)ˣ) (y : Fin m → ZMod p) :
    (scaledPhase B ha hn X r y : Matrix d d ℂ)ᴴ =
      (scaledPhase B ha hn X r (-y) : Matrix d d ℂ) := by
  rw [scaledPhase_matrix, scaledPhase_matrix, ← (X r).adjoint, map_neg]

end Displacements

local notation "D" => Fin (p ^ (m / 2))

/-- Realize the form using a specified splitting and a specified enumeration
of its complement. Keeping both choices fixed is essential for phase scaling. -/
private def splitRepresentation (h₂ : (2 : ZMod p) ≠ 0)
    {L R : Submodule (ZMod p) (Fin m → ZMod p)} [Fintype R]
    (hi : L ≤ B.orthogonal L) (hc : IsCompl L R) (f : R ≃ D) :
    CoreTensor.Representation B D := by
  classical
  let e := (Submodule.prodEquivOfIsCompl L R hc).symm
  let A := Matrix.reindexAlgEquiv ℂ ℂ f
  have split (v : Fin m → ZMod p) : (e v).1.val + (e v).2.val = v :=
    (Submodule.prodEquivOfIsCompl L R hc).apply_symm_apply v
  refine ⟨fun v => A (PhysicalWeyl.matrix B (e v)), ?_, ?_, ?_, ?_⟩
  · have h : PhysicalWeyl.matrix B (0 : L × R) = 1 := by
      rw [PhysicalWeyl.zero]
      ext i j : 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    change A (PhysicalWeyl.matrix B (e 0)) = 1
    rw [map_zero, h, map_one]
  · intro v w

    rw [← map_mul, PhysicalWeyl.mul B ha h₂ hi, split, split, map_smul, map_add]
  · intro v
    change A (PhysicalWeyl.matrix B (e (-v))) = (A (PhysicalWeyl.matrix B (e v)))ᴴ
    rw [map_neg, ← PhysicalWeyl.adjoint B ha h₂]
    rfl
  · intro v
    rw [Matrix.trace_map, PhysicalWeyl.trace B hn hi hc, Fintype.card_congr f]
    simp

include ha hn in
/-- The shift test and the unscaled exponent are independent of the nonzero
multiplier. The flag and Fourier constructions can use the same functions. -/
theorem exists_scaled_phase (h₂ : (2 : ZMod p) ≠ 0) :
    ∃ X : ∀ r : (ZMod p)ˣ, CoreTensor.Representation ((r : ZMod p) • B) D,
      ∃ (φ : (Fin m → ZMod p) → D → D → ZMod p) (active : (Fin m → ZMod p) → D → D → Bool),
        ∀ r k a i, (scaledPhase B ha hn X r k : Matrix D D ℂ) a i =
          if active k a i then ZMod.stdAddChar ((r : ZMod p) * φ k a i) else 0 := by
  classical
  obtain ⟨L, R, heq, hc, hdim⟩ := PhysicalWeyl.lagrangian B ha hn
  have hcard : Fintype.card R = p ^ (m / 2) := by
    simp only [Module.finrank_pi, Fintype.card_fin] at hdim
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    congr 1
    omega
  let f : R ≃ D := Fintype.equivFinOfCardEq hcard
  have hi (r : (ZMod p)ˣ) : L ≤ ((r : ZMod p) • B).orthogonal L := by
    intro x hx y hy
    change (r : ZMod p) * B y x = 0
    rw [show B y x = 0 from heq.le hx y hy, mul_zero]
  let X (r : (ZMod p)ˣ) := splitRepresentation ((r : ZMod p) • B)
    (scaled_alt B ha r) (scaled_nondegenerate B hn r) h₂ (hi r) hc f
  let v (k : Fin m → ZMod p) := (Submodule.prodEquivOfIsCompl L R hc).symm (-DualMask.dual B hn k)
  refine ⟨X, fun k _ i => PhysicalWeyl.phase B (v k) (f.symm i),
    fun k a i => decide (f.symm a = (v k).2 + f.symm i), ?_⟩
  intro r k a i
  rw [scaledPhase_matrix]
  change PhysicalWeyl.matrix ((r : ZMod p) • B) (v k) (f.symm a) (f.symm i) = _
  have hphase : PhysicalWeyl.phase ((r : ZMod p) • B) (v k) (f.symm i) =
      (r : ZMod p) * PhysicalWeyl.phase B (v k) (f.symm i) := by
    simp only [PhysicalWeyl.phase, LinearMap.smul_apply, smul_eq_mul, mul_add, mul_div_assoc]
  by_cases h : f.symm a = (v k).2 + f.symm i <;> simp [PhysicalWeyl.matrix, hphase, h]

end Delayed.Proof

end
end


