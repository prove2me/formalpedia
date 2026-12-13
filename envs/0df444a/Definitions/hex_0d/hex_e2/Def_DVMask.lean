-- Prove2me | Definitions.hex_0d.hex_e2.Def_DVMask
-- name    : DVMask
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:12:41.188592+00:00
-- url     : https://prove2.me/theorems/0de23a54-74fc-544e-9dfd-496d2dc5e09f
-- title:
--   Mixed products of a channel and its conjugate
-- statement:
--   Joint purity bounds combine single-flag estimates and a moment bound. Scaling and relabeling preserve the mixed-product bounds and give the output test at the specified rate.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.MixedMoment, Delayed.Proof.JointPurity, Delayed.Proof.MixedRate, Delayed.Proof.PurityBudget.

import Definitions.hex_f5.hex_6d.Def_DVFactors

section

/- Delayed.Proof.MixedMoment -/
/-!
# Moment and trace identities for two words

Splitting a function on a disjoint union gives a pair of functions.
Using the same splitting on the Fourier labels and on the matrix
indices transfers the moment estimate to the joint input register.
-/

open Nonadditivity Nonadditivity.Entropy Nonadditivity.DeterministicCatalogue
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {i j : ℕ} {V W d e : Type} [Fintype d]

theorem word_basis_card [Fintype V] (i : ℕ) (hX : Fintype.card V = Fintype.card d ^ 2) :
    Fintype.card (Fin i → V) = Fintype.card (Fin i → d) ^ 2 := by
  simp only [Fintype.card_fun, hX, ← pow_mul]
  rw [Nat.mul_comm]

theorem pair_basis_card [Fintype V] [Fintype W] [Fintype e]
    (hX : Fintype.card V = Fintype.card d ^ 2) (hY : Fintype.card W = Fintype.card e ^ 2) :
    Fintype.card (V × W) = Fintype.card (d × e) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, hX, hY, mul_pow]

theorem word_orth [DecidableEq V] (X : Fin i → V → Matrix d d ℂ)
    (hX : ∀ k v u, ((X k v)ᴴ * X k u).trace = if v = u then (Fintype.card d : ℂ) else 0)
    (x y : Fin i → V) :
    ((Moment.blockTensor (fun k => X k (x k)))ᴴ * Moment.blockTensor (fun k => X k (y k))).trace =
      if x = y then (Fintype.card (Fin i → d) : ℂ) else 0 := by
  rw [tensor_adjoint, BlockWeyl.tensor_mul, tensor_trace]
  simp [hX, Fintype.prod_ite_zero, funext_iff]

theorem pair_orth [Fintype e] [DecidableEq V] [DecidableEq W]
    (X : V → Matrix d d ℂ) (Y : W → Matrix e e ℂ)
    (hX : ∀ v u, ((X v)ᴴ * X u).trace = if v = u then (Fintype.card d : ℂ) else 0)
    (hY : ∀ v u, ((Y v)ᴴ * Y u).trace = if v = u then (Fintype.card e : ℂ) else 0)
    (x y : V × W) :
    ((X x.1 ⊗ₖ Y x.2)ᴴ * (X y.1 ⊗ₖ Y y.2)).trace =
      if x = y then (Fintype.card (d × e) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hX, hY]
  by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2 <;> simp [Prod.ext_iff, hx, hy]

theorem mixed_moment [Fintype V] [DecidableEq d]
    (X : Fin i → V → Matrix d d ℂ) (Y : Fin j → V → Matrix d d ℂ) (w : V → ℝ) (C : ℝ)
    (h : ∀ ρ : DensityMatrix (Fin i ⊕ Fin j → d),
      (∑ v : Fin i ⊕ Fin j → V, (∏ k, w (v k)) *
        Complex.normSq (ρ.matrix * Moment.blockTensor (fun k => Sum.elim X Y k (v k))).trace) ≤
      C ^ Fintype.card (Fin i ⊕ Fin j))
    (ρ : DensityMatrix ((Fin i → d) × (Fin j → d))) :
    (∑ x : Fin i → V, ∑ y : Fin j → V, (∏ k, w (x k)) * (∏ k, w (y k)) *
      Complex.normSq (ρ.matrix * (Moment.blockTensor (fun k => X k (x k)) ⊗ₖ
        Moment.blockTensor (fun k => Y k (y k)))).trace) ≤ C ^ (i + j) := by
  let E := Equiv.sumArrowEquivProdArrow (Fin i) (Fin j) d
  let F := Equiv.sumArrowEquivProdArrow (Fin i) (Fin j) V
  let P (z : (Fin i → V) × (Fin j → V)) :=
    Moment.blockTensor (fun k => X k (z.1 k)) ⊗ₖ Moment.blockTensor (fun k => Y k (z.2 k))
  have split (v : Fin i ⊕ Fin j → V) :
      Moment.blockTensor (fun k => Sum.elim X Y k (v k)) = (P (F v)).submatrix E E := by
    ext x y : 1
    change (∏ k, Sum.elim X Y k (v k) (x k) (y k)) = _
    rw [Fintype.prod_sum_type]
    rfl
  have coeff (v : Fin i ⊕ Fin j → V) :
      ((ρ.reindex E.symm).matrix * Moment.blockTensor (fun k => Sum.elim X Y k (v k))).trace =
        (ρ.matrix * P (F v)).trace := by
    rw [split]
    change (ρ.matrix.submatrix E E * (P (F v)).submatrix E E).trace = _
    rw [Matrix.submatrix_mul_equiv, FreeBridge.trace_submatrix_equiv]
  let g (z : (Fin i → V) × (Fin j → V)) :=
    (∏ k, w (z.1 k)) * (∏ k, w (z.2 k)) * Complex.normSq (ρ.matrix * P z).trace
  have bound := h (ρ.reindex E.symm)
  simp only [coeff, Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_fin] at bound
  change (∑ v, g (F v)) ≤ C ^ (i + j) at bound
  rw [F.sum_comp, Fintype.sum_prod_type] at bound
  exact bound

end Delayed.Proof

end

section

/- Delayed.Proof.JointPurity -/
/-!
# Purity of two flagged channel words

Parseval's identity applies to each diagonal flag block. At a fixed
Fourier label, summing the squared coefficients over all flags yields
a product of one-letter sums. The input may be entangled across both
words.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy Finset
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {A B V d ζ κ η : Type}

private theorem coefficient_sum [Fintype A] [Fintype B] {i j : ℕ}
    (c : A → V → ℂ) (b : B → V → ℂ) (x : Fin i → V) (y : Fin j → V) :
    (∑ a : (Fin i → A) × (Fin j → B),
      Complex.normSq ((∏ k, c (a.1 k) (x k)) * (∏ k, b (a.2 k) (y k)))) =
    (∏ k, ∑ a, Complex.normSq (c a (x k))) * (∏ k, ∑ a, Complex.normSq (b a (y k))) := by
  rw [Fintype.sum_prod_type]
  simp only [Complex.normSq_mul, map_prod, Fintype.prod_sum]
  rw [sum_mul]
  simp only [mul_sum]

variable [Fintype d] [DecidableEq d] [Nonempty d] [Fintype κ]
  [Fintype V] [DecidableEq V]

private theorem action_purity {o F : Type} [Fintype o] [DecidableEq o] [Fintype F]
    (T : KrausChannel d o κ) (e : F × d ≃ o) (W : V → Matrix d d ℂ) (c : F → V → ℂ)
    (sparse : ∀ k, ∃ a, ∀ b, b ≠ a → ∀ x y, T.kraus k (e (b,x)) y = 0)
    (action : ∀ a v, (∑ k, let R := (T.kraus k).submatrix (fun x => e (a,x)) id
      Rᴴ * W v * R) = c a v • W v)
    (card : Fintype.card V = Fintype.card d ^ 2)
    (orth : ∀ v u, ((W v)ᴴ * W u).trace = if v = u then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) :
    (Fintype.card d : ℝ) * (T.output ρ).purity =
      ∑ v, (∑ a, Complex.normSq (c a v)) * Complex.normSq (ρ.matrix * W v).trace := by
  have off := flag_off T (fun a x => e (a,x)) sparse ρ
  rw [flag_purity _ e off W card orth, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [flag_trace T (fun x => e (a,x)) (W v) _ (action a v) ρ, Complex.normSq_mul]

theorem joint_purity [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype η]
    (T : ζ → KrausChannel d (A × d) κ) (S : ζ → KrausChannel d (B × d) η)
    (W X : ζ → V → Matrix d d ℂ) (c : A → V → ℂ) (b : B → V → ℂ)
    (sparseT : ∀ r k, ∃ a, ∀ t, t ≠ a → ∀ x y, (T r).kraus k (t,x) y = 0)
    (sparseS : ∀ r k, ∃ a, ∀ t, t ≠ a → ∀ x y, (S r).kraus k (t,x) y = 0)
    (hT : ∀ r a v, (∑ k, let R := ((T r).kraus k).submatrix (Prod.mk a) id
      Rᴴ * W r v * R) = c a v • W r v)
    (hS : ∀ r a v, (∑ k, let R := ((S r).kraus k).submatrix (Prod.mk a) id
      Rᴴ * X r v * R) = b a v • X r v)
    (card : Fintype.card V = Fintype.card d ^ 2)
    (orthW : ∀ r x y, ((W r x)ᴴ * W r y).trace = if x = y then (Fintype.card d : ℂ) else 0)
    (orthX : ∀ r x y, ((X r x)ᴴ * X r y).trace = if x = y then (Fintype.card d : ℂ) else 0)
    (i j : ℕ) (z : Fin i → ζ) (w : Fin j → ζ)
    (ρ : DensityMatrix ((Fin i → d) × (Fin j → d))) :
    (Fintype.card ((Fin i → d) × (Fin j → d)) : ℝ) *
        (((wordTuple T i z).tensor (wordTuple S j w)).output ρ).purity =
    ∑ x : Fin i → V, ∑ y : Fin j → V,
      (∏ k, ∑ a, Complex.normSq (c a (x k))) * (∏ k, ∑ a, Complex.normSq (b a (y k))) *
      Complex.normSq (ρ.matrix * (Moment.blockTensor (fun k => W (z k) (x k)) ⊗ₖ
        Moment.blockTensor (fun k => X (w k) (y k)))).trace := by
  let P (x : Fin i → V) := Moment.blockTensor (fun k => W (z k) (x k))
  let Q (y : Fin j → V) := Moment.blockTensor (fun k => X (w k) (y k))
  let M (v : (Fin i → V) × (Fin j → V)) := P v.1 ⊗ₖ Q v.2
  let C (a : (Fin i → A) × (Fin j → B)) (v : (Fin i → V) × (Fin j → V)) :=
    (∏ k, c (a.1 k) (v.1 k)) * (∏ k, b (a.2 k) (v.2 k))
  have sparse := tensor_sparse (wordTuple T i z) (wordTuple S j w) wordFlag wordFlag
    (word_sparse T sparseT i z) (word_sparse S sparseS j w)
  have orth := pair_orth P Q
    (word_orth (fun k => W (z k)) (fun k => orthW (z k)))
    (word_orth (fun k => X (w k)) (fun k => orthX (w k)))
  have identity := action_purity ((wordTuple T i z).tensor (wordTuple S j w))
    (jointFlagEquiv A d B d i j) M C sparse
    (fun a v => tensor_heisenberg _ _ (wordFlag a.1) (wordFlag a.2) (P v.1) (Q v.2)
      (word_heisenberg T W (fun _ => c) hT i z a.1 v.1)
      (word_heisenberg S X (fun _ => b) hS j w a.2 v.2))
    (pair_basis_card (word_basis_card i card) (word_basis_card j card)) orth ρ
  rw [identity, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact congrArg (fun t => t * Complex.normSq (ρ.matrix * M (x,y)).trace) (coefficient_sum c b x y)

end Delayed.Proof

end

section

/- Delayed.Proof.MixedRate -/
/-!
# The mixed purity estimate in bits

Taking the negative logarithm of the purity separates the two per-site
targets. The moment threshold costs exactly `e` bits per block.
-/

open Nonadditivity Nonadditivity.Entropy

namespace Delayed.Proof

variable {o : Type} [Fintype o] [DecidableEq o]

theorem renyiBits_two (ρ : DensityMatrix o) :
    renyiBits 2 ρ = -Scalar.log2 ρ.purity := by
  norm_num [renyiBits, DensityMatrix.purity, distributionPurity, Real.rpow_two]
  ring

theorem mixed_rate (p m a b q i j e : ℕ) [Fact p.Prime]
    (hm : Even m) (ha : 0 < a) (hq : 0 < q) (H : ℝ) (hH : 0 < H)
    (ρ : DensityMatrix o)
    (h : (↑((p^(m/2))^i * (p^(m/2))^j : ℕ) : ℝ) * ρ.purity ≤
      (((((a:ℝ)+b)*q)^m)⁻¹ * (H^m)⁻¹)^i * ((((p-1:ℕ):ℝ)^m)⁻¹)^j *
      ((2:ℝ)^e * (Real.sqrt H)^m)^(i+j)) :
    i * (m * maskTarget p a b q (Scalar.log2 H/2)) +
    j * (m * partnerTarget p (Scalar.log2 H/2)) - ((i:ℝ)+j)*e ≤ renyiBits 2 ρ := by
  have hp := (Fact.out : p.Prime).pos
  have hp' := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have half : ((m / 2 : ℕ) : ℝ) = m / (2 : ℝ) := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast Nat.div_mul_cancel hm.two_dvd
  simp only [Nat.cast_mul, Nat.cast_pow] at h
  have hlog := Real.log_le_log (mul_pos (by positivity) ρ.purity_pos) h
  rw [Real.log_mul (by positivity) ρ.purity_pos.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Real.log_inv, Nat.cast_add, half] at hlog
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Real.log_inv, Real.log_sqrt hH.le] at hlog
  rw [renyiBits_two]
  unfold maskTarget partnerTarget Scalar.log2
  rw [Nat.cast_mul, Nat.cast_add, ← neg_div, le_div_iff₀ Scalar.log_two_pos]
  have htwo := Scalar.log_two_pos
  field_simp
  linarith only [hlog]

end Delayed.Proof

end

section

/- Delayed.Proof.PurityBudget -/
/-!
# Separating flag mass from the radial moment

After summing over the flags, the factors independent of frequency
contribute once per letter, including the empty product.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Finset
open scoped Matrix Kronecker

namespace Delayed.Proof

theorem purity_budget {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {i j : ℕ}
    (c : A → V → ℂ) (b : B → V → ℂ) (w : V → ℝ)
    (L R C : ℝ) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (left : ∀ v, (∑ a, Complex.normSq (c a v)) = L * w v)
    (right : ∀ v, (∑ a, Complex.normSq (b a v)) = R * w v)
    (f : (Fin i → V) → (Fin j → V) → ℝ)
    (moment : (∑ x, ∑ y, (∏ k, w (x k)) * (∏ k, w (y k)) * f x y) ≤ C ^ (i+j)) :
    (∑ x, ∑ y, (∏ k, ∑ a, Complex.normSq (c a (x k))) *
      (∏ k, ∑ a, Complex.normSq (b a (y k))) * f x y) ≤ L^i * R^j * C^(i+j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left moment (by positivity : 0 ≤ L^i * R^j))
  simp only [left, right, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_sum]
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  ring

end Delayed.Proof

end

section

/- Delayed.Proof.MixedOutput -/
/-!
# The order-two bound for a pair of words

The two physical systems need only satisfy the displacement identities
and a common weighted moment bound. The joint input need not factor.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.PhysicalSprinkling Finset
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime] {ζ : Type} [Nonempty ζ]
local notation "D" => Fin (p^(m/2))
local notation "V" => Fin m → ZMod p

theorem mixed_output (a b q e : ℕ) (ha : 0 < a) (hq : 0 < q) (hqp : q ≤ p)
    (Q : QualitativeParameters.Bounds p) (hl : Q.l = (a:ℝ)/(a+(b:ℝ))) (hr : (q:ℝ) = Q.root)
    (hm : Even m) (U : ζ → V → unitary (Matrix D D ℂ)) (S T : ζ → System p m D)
    (hS : ∀ r y, (S r).U y = U r y)
    (hT : ∀ r y, (T r).U y = BellOutput.conjugateUnitary (U r y))
    {i j : ℕ} (z : Fin i → ζ) (w : Fin j → ζ)
    (ρ : DensityMatrix ((Fin i → D) × (Fin j → D)))
    (moment : let mass (v : V) := Q.u ^ (univ.filter (fun k => v k ≠ 0)).card
      (∑ x : Fin i → V, ∑ y : Fin j → V, (∏ k, mass (x k)) * (∏ k, mass (y k)) *
        Complex.normSq (ρ.matrix * (Moment.blockTensor (fun k => (S (z k)).W (x k)) ⊗ₖ
          Moment.blockTensor (fun k => (T (w k)).W (y k)))).trace) ≤
        ((2:ℝ)^e * (Real.sqrt (1+Q.k*Q.u^2))^m)^(i+j)) :
    let A := Scalar.log2 (1+Q.k*Q.u^2)/2
    let P := fun r => splitMask p a b q ha hq (U r)
    let R := fun r => Dilation.partner hq (U r)
    letI : DecidableEq (Fin m → Fin (a*p) ⊕ Fin (b*q)) := inferInstance
    letI : DecidableEq (Fin m → (ZMod p)ˣ) := inferInstance
    i * (m * maskTarget p a b q A) + j * (m * partnerTarget p A) - ((i:ℝ)+j)*e ≤
      renyiBits 2 (((wordTuple P i z).tensor (wordTuple R j w)).output ρ) := by
  intro A P R
  letI : DecidableEq (Fin m → Fin (a*p) ⊕ Fin (b*q)) := inferInstance
  letI : DecidableEq (Fin m → (ZMod p)ˣ) := inferInstance
  let H := 1+Q.k*Q.u^2
  let mass (v : V) := Q.u ^ (univ.filter (fun k => v k ≠ 0)).card
  have hk := Q.kpos
  have pos : 0 < H := by unfold H; positivity
  have identity := joint_purity P R (fun r => (S r).W) (fun r => (T r).W)
    (maskFactor p a b q) (partnerFactor q) (fun r => split_sparse a b q ha hq (U r))
    (fun r => partner_sparse hq (U r))
    (fun r => split_block_fourier a b q ha hq (U r) (S r).W
      (fun y v => by rw [← hS]; exact (S r).conj y v))
    (fun r => partner_block_fourier hq (U r) (T r).W
      (fun y v => by rw [← hT]; exact (T r).conj y v))
    (by obtain ⟨r⟩ := ‹Nonempty ζ›; exact (S r).card)
    (fun r => (S r).orth) (fun r => (T r).orth) i j z w ρ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at identity
  apply mixed_rate p m a b q i j e hm ha hq H pos
  rw [identity]
  apply purity_budget (maskFactor p a b q) (partnerFactor q) mass _ _ _ (by positivity)
    (by positivity) (mask_factor_sum p a b q ha hq Q hl hr) _ _ moment
  intro v
  rw [partner_factor_sum hq hqp, Fintype.card_fun, Fintype.card_fin, Fintype.card_units,
    ZMod.card, Nat.cast_pow]
  simp only [mass, Q.u_eq, hr]

end Delayed.Proof

end

section

/- Delayed.Proof.RelabelPhase -/
/-!
# Fourier coordinates for scaled displacements

Using the reciprocal scale on Fourier labels absorbs the scale on noise
labels. Entrywise conjugation first changes the sign of the form. Thus
the mask and its partner both use the same displacement convention.
-/

noncomputable section

namespace Delayed.Proof

open Nonadditivity Nonadditivity.CoreTensor
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]

theorem scaled_chart (J : RandomForm.UpperPairs (Fin m) → ZMod p) (r : (ZMod p)ˣ) :
    (ChartCore.matrix ((r : ZMod p) • J)).toBilin' =
      (r : ZMod p) • (ChartCore.matrix J).toBilin' := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simp only [LinearMap.smul_apply, PhysicalWeyl.alternating_eq, RandomForm.alternating,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
  {d : Type} [Fintype d] [DecidableEq d]

private def reciprocalRepresentation (r : (ZMod p)ˣ) (Y : Representation ((r : ZMod p) • B) d) :
    Representation (((r⁻¹ : (ZMod p)ˣ) : ZMod p) • B) d where
  W v := Y.W (((r⁻¹ : (ZMod p)ˣ) : ZMod p) • v)
  zero := by rw [smul_zero, Y.zero]
  mul v w := by
    rw [Y.mul, smul_add]
    have hr : ((r⁻¹ : (ZMod p)ˣ) : ZMod p) * (r : ZMod p) = 1 := r.inv_val
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc]
    rw [mul_assoc _ _ (r : ZMod p), hr, mul_one]
  adjoint v := by rw [smul_neg, Y.adjoint]
  trace v := by rw [Y.trace]; simp only [smul_eq_zero, r⁻¹.ne_zero, false_or]

private def conjugateRepresentation (r : (ZMod p)ˣ) (Y : Representation ((r : ZMod p) • B) d) :
    Representation (((-r : (ZMod p)ˣ) : ZMod p) • B) d where
  W v := (Y.W v).map (starRingEnd ℂ)
  zero := by rw [Y.zero, Matrix.map_one _ (map_zero _) (map_one _)]
  mul v w := by
    rw [← Matrix.map_mul, Y.mul, Matrix.map_smul' _ _ _ (map_mul _)]
    simp only [starRingEnd_apply, Weyl.char_star, LinearMap.smul_apply, Units.val_neg,
      smul_eq_mul, neg_mul, neg_div]
  adjoint v := by
    rw [Y.adjoint]
    exact Matrix.conjTranspose_map _ (fun _ => rfl)
  trace v := by
    rw [← AddMonoidHom.map_trace, Y.trace]
    split <;> simp

variable (ha : B.IsAlt) (hn : B.Nondegenerate)
  (X : ∀ r : (ZMod p)ˣ, Representation ((r : ZMod p) • B) d)

/-- Fourier tests for a mask with multiplier `r`. -/
def maskRepresentation (r : (ZMod p)ˣ) :
    Representation (((r⁻¹ : (ZMod p)ˣ) : ZMod p) • B) d :=
  reciprocalRepresentation B r (X r)

/-- Fourier tests for a dilation with multiplier `r`. -/
def partnerRepresentation (r : (ZMod p)ˣ) :
    Representation ((((-r)⁻¹ : (ZMod p)ˣ) : ZMod p) • B) d :=
  reciprocalRepresentation B (-r) (conjugateRepresentation B r (X r))

private theorem reciprocal_displacement (r : (ZMod p)ˣ) (Y : Representation ((r : ZMod p) • B) d)
    (y : Fin m → ZMod p) :
    (DualMask.displacement _ (scaled_alt B ha r⁻¹) (scaled_nondegenerate B hn r⁻¹)
      (reciprocalRepresentation B r Y) y : Matrix d d ℂ) = Y.W (-DualMask.dual B hn y) := by
  change Y.W (((r⁻¹ : (ZMod p)ˣ) : ZMod p) •
    -DualMask.dual _ (scaled_nondegenerate B hn r⁻¹) y) = _
  rw [smul_neg, ← map_smul, scaled_dual]

theorem maskRepresentation_displacement (r : (ZMod p)ˣ) (y : Fin m → ZMod p) :
    DualMask.displacement _ (scaled_alt B ha r⁻¹) (scaled_nondegenerate B hn r⁻¹)
      (maskRepresentation B X r) y = scaledPhase B ha hn X r y := by
  apply Subtype.ext
  exact (reciprocal_displacement B ha hn r (X r) y).trans (scaledPhase_matrix B ha hn X r y).symm

theorem partnerRepresentation_displacement (r : (ZMod p)ˣ) (y : Fin m → ZMod p) :
    DualMask.displacement _ (scaled_alt B ha (-r)⁻¹) (scaled_nondegenerate B hn (-r)⁻¹)
      (partnerRepresentation B X r) y = BellOutput.conjugateUnitary (scaledPhase B ha hn X r y) := by
  apply Subtype.ext
  refine (reciprocal_displacement B ha hn (-r) (conjugateRepresentation B r (X r)) y).trans ?_
  exact congrArg (fun M : Matrix d d ℂ => M.map (starRingEnd ℂ)) (scaledPhase_matrix B ha hn X r y).symm

end Delayed.Proof

end
end

section

/- Delayed.Proof.WordMoment -/
/-!
# The weighted moment for arbitrary words

We use the regular representation comparison and the two-copy argument of
CatalogueSharpMoment with an arbitrary common norm bound. In particular
the overhead can be fixed before the width and the length of the word.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.DeterministicFrequency Nonadditivity.DeterministicCatalogue
open Nonadditivity.CoreTensor Nonadditivity.BlockCoordinates Finset
open scoped Matrix.Norms.L2Operator Kronecker Matrix Classical

namespace Delayed.Proof

variable {p m n : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

theorem doubled_norm_bound (J : Forms p m) (X : Representation (ChartCore.matrix J).toBilin' d)
    (two : (2:ZMod p) ≠ 0) {α C : ℝ} (ok : ‖RandomMoment.radialOperator J α‖ ≤ C) :
    ‖∑ v, ((α:ℂ)^(univ.filter (fun i => v i ≠ 0)).card) • ((X.W v) ⊗ₖ (X.W v)ᴴ)‖ ≤ C := by
  rw [RandomMoment.doubled_norm_eq_regular J X.W two X.zero _ X.adjoint X.trace]
  · exact ok
  · intro v w
    simpa only [PhysicalWeyl.alternating_eq] using! X.mul v w

theorem block_moment {ι : Type} [Fintype ι] [DecidableEq ι] (J : ι → Forms p m)
    (X : ∀ j, Representation (ChartCore.matrix (J j)).toBilin' d)
    (two : (2:ZMod p) ≠ 0) {α C : ℝ}
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) α‖ ≤ C)
    (ρ : Entropy.DensityMatrix (ι → d)) :
    (∑ v : ι → Fin m → ZMod p, (∏ j, α ^ (univ.filter (fun i => v j i ≠ 0)).card) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (v j))).trace)
      ≤ C ^ Fintype.card ι := by
  let w (v : Fin m → ZMod p) := α^(univ.filter (fun i => v i ≠ 0)).card
  apply DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (X j).W)
  · exact fun j => Moment.doubled_isHermitian w (X j).W (fun v => by simp [w]) (X j).adjoint
  · intro j
    simpa only [w,Complex.ofReal_pow] using! doubled_norm_bound (J j) (X j) two (pass j)

theorem word_moment (J : Fin n → Forms p m)
    (X : ∀ j, Representation (ChartCore.matrix (J j)).toBilin' d)
    (two : (2:ZMod p) ≠ 0) (Q : QualitativeParameters.Bounds p) (hm : 0 < m) (e : ℕ)
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) Q.u‖ ≤
      (2:ℝ)^e * (Real.sqrt (1+Q.k*Q.u^2))^m) (ρ : Entropy.DensityMatrix (Fin n → d)) :
    let Y := manyRepresentation (fun j => (ChartCore.matrix (J j)).toBilin') X
    (∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*((e:ℝ)*Real.log 2/m + Real.log (1+Q.k*Q.u^2)/2)) := by
  intro Y
  let w (v : Fin m → ZMod p) := Q.u^(univ.filter (fun i => v i ≠ 0)).card
  let f (vs : Fin n → Fin m → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (vs j))).trace
  simp_rw [LocalChart.radial_weight (n:=n) (m:=m) Q.u]
  refine ((blocks (p:=p) n m).toEquiv.sum_comp f).le.trans ((block_moment J X two pass ρ).trans_eq ?_)
  have hk := Q.kpos
  rw [Fintype.card_fin, moment_threshold_log m e _ (by positivity), ← Real.exp_nat_mul, Nat.cast_mul]
  congr 1
  field_simp

end Delayed.Proof

end

section

/- Delayed.Proof.ScaledMoments -/
/-!
# The moment estimate after reciprocal relabeling

Conjugation changes the sign of the second multiplier. The same radial
test covers all choices on both sides, including words of length zero.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.CoreTensor
open Nonadditivity.DeterministicFrequency Finset
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "V" => Fin m → ZMod p

theorem chart_moment {ι : Type} [Fintype ι] [DecidableEq ι] (J : ι → Forms p m)
    (B : ι → LinearMap.BilinForm (ZMod p) V) (eq : ∀ j, B j = (ChartCore.matrix (J j)).toBilin')
    (X : ∀ j, Representation (B j) d)
    (two : (2:ZMod p) ≠ 0) {α C : ℝ}
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) α‖ ≤ C)
    (ρ : DensityMatrix (ι → d)) :
    (∑ v : ι → V, (∏ j, α ^ (univ.filter (fun i => v j i ≠ 0)).card) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (v j))).trace)
      ≤ C ^ Fintype.card ι := by
  have hB : B = fun j => (ChartCore.matrix (J j)).toBilin' := funext eq
  clear eq
  subst B
  exact block_moment J X two pass ρ

theorem scaled_moments (J : Forms p m) (two : (2:ZMod p) ≠ 0) {α C : ℝ}
    (pass : ∀ r : (ZMod p)ˣ, ‖RandomMoment.radialOperator ((r : ZMod p) • J) α‖ ≤ C)
    (X : ∀ r : (ZMod p)ˣ, Representation ((r : ZMod p) • (ChartCore.matrix J).toBilin') d)
    {i j : ℕ} (z : Fin i → (ZMod p)ˣ) (w : Fin j → (ZMod p)ˣ)
    (ρ : DensityMatrix ((Fin i → d) × (Fin j → d))) :
    let B := (ChartCore.matrix J).toBilin'
    let mass (v : V) := α ^ (univ.filter (fun k => v k ≠ 0)).card
    (∑ x : Fin i → V, ∑ y : Fin j → V, (∏ k, mass (x k)) * (∏ k, mass (y k)) *
      Complex.normSq (ρ.matrix * (Moment.blockTensor (fun k => (maskRepresentation B X (z k)).W (x k)) ⊗ₖ
        Moment.blockTensor (fun k => (partnerRepresentation B X (w k)).W (y k)))).trace) ≤
        C ^ (i+j) := by
  intro B mass
  let W k := (maskRepresentation B X (z k)).W
  let Y k := (partnerRepresentation B X (w k)).W
  apply mixed_moment W Y mass C _ ρ
  let r : Fin i ⊕ Fin j → (ZMod p)ˣ := Sum.elim (fun k => (z k)⁻¹) (fun k => (-w k)⁻¹)
  let Z : ∀ k, Representation ((r k : ZMod p) • B) d := fun k => by
    cases k with
    | inl l => exact maskRepresentation B X (z l)
    | inr l => exact partnerRepresentation B X (w l)
  have same : Sum.elim W Y = fun k => (Z k).W := by funext k; cases k <;> rfl
  rw [same]
  exact chart_moment (fun k => (r k : ZMod p) • J) (fun k => (r k : ZMod p) • B)
    (fun k => (scaled_chart J (r k)).symm) Z two (fun k => pass (r k))

end Delayed.Proof

end

section

/- Delayed.Proof.ScaledMixed -/
/-!
# Entropy of mixed words of scalar multiples

The dilation side uses the conjugate displacement. The Fourier bases
are indexed by the reciprocal and the negative reciprocal respectively.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.CoreTensor Nonadditivity.DeterministicFrequency
open scoped Matrix.Norms.L2Operator
namespace Delayed.Proof

variable {p m e : ℕ} [Fact p.Prime]

theorem scaled_mixed_rate (a b q : ℕ) (ha : 0 < a) (hq : 0 < q) (hqp : q ≤ p)
    (Q : QualitativeParameters.Bounds p) (hl : Q.l = (a:ℝ)/(a+(b:ℝ))) (hr : (q:ℝ) = Q.root)
    (two : (2:ZMod p) ≠ 0) (hm : Even m)
    (J : Forms p m) (alt : (ChartCore.matrix J).toBilin'.IsAlt)
    (nd : (ChartCore.matrix J).toBilin'.Nondegenerate)
    (pass : ∀ r : (ZMod p)ˣ, ‖RandomMoment.radialOperator ((r:ZMod p) • J) Q.u‖ ≤
      (2:ℝ)^e * (Real.sqrt (1+Q.k*Q.u^2))^m)
    (X : ∀ r : (ZMod p)ˣ, Representation ((r : ZMod p) • (ChartCore.matrix J).toBilin')
      (Fin (p^(m/2)))) (i j : ℕ) (z : Fin i → (ZMod p)ˣ) (w : Fin j → (ZMod p)ˣ) :
    let U := scaledPhase (ChartCore.matrix J).toBilin' alt nd X
    let S := fun r => splitMask p a b q ha hq (U r)
    let T := fun r => Dilation.partner hq (U r)
    let A := Scalar.log2 (1+Q.k*Q.u^2)/2
    letI : DecidableEq (Fin m → Fin (a*p) ⊕ Fin (b*q)) := inferInstance
    letI : DecidableEq (Fin m → (ZMod p)ˣ) := inferInstance
    ∀ ρ, i * (m * maskTarget p a b q A) + j * (m * partnerTarget p A) - ((i:ℝ)+j)*e ≤
      renyiBits 2 (((wordChannel S i z).tensor (wordChannel T j w)).output ρ) := by
  intro U S T A ρ
  letI : DecidableEq (Fin m → Fin (a*p) ⊕ Fin (b*q)) := inferInstance
  letI : DecidableEq (Fin m → (ZMod p)ˣ) := inferInstance
  let B := (ChartCore.matrix J).toBilin'
  let P (r : (ZMod p)ˣ) := SprinklingChart.system _ (scaled_alt B alt r⁻¹)
    (scaled_nondegenerate B nd r⁻¹) two (maskRepresentation B X r) (Dilation.word_card p m hm)
  let R (r : (ZMod p)ˣ) := SprinklingChart.system _ (scaled_alt B alt (-r)⁻¹)
    (scaled_nondegenerate B nd (-r)⁻¹) two (partnerRepresentation B X r) (Dilation.word_card p m hm)
  rw [← wordTuple_tensor_renyiBits S i z T j w]
  exact mixed_output a b q e ha hq hqp Q hl hr hm U P R
    (maskRepresentation_displacement B alt nd X) (partnerRepresentation_displacement B alt nd X)
    z w _ (scaled_moments J two pass X z w _)

end Delayed.Proof

end


