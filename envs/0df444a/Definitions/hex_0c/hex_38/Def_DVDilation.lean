-- Prove2me | Definitions.hex_0c.hex_38.Def_DVDilation
-- name    : DVDilation
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:05:56.920081+00:00
-- url     : https://prove2.me/theorems/0c385add-be09-5f02-a22d-15524d64a819
-- title:
--   Dilation of a flagged Weyl channel
-- statement:
--   The dilation records the mask and displacement labels of a Weyl channel. Its conjugate partner and their products admit a common system of coordinates. The error basis supplies a uniform unitary average on each input space.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.BellColumns, CapacityGap.SubsetCapacity, CapacityGap.Dilation, CapacityGap.DilationMoment.

import Definitions.hex_f6.hex_02.Def_DVGeometry
import Definitions.hex_c2.hex_7a.Def_ECBase03

section

/- CapacityGap.BellColumns -/
noncomputable section
namespace Nonadditivity.BellColumns
open Finset Entropy Channels
open scoped Classical Matrix Kronecker ComplexOrder
variable {d G F : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F]
variable (W : G → Matrix d d ℂ)
    (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d) ≃ G)

/-- The output index G represents the physical two-register basis through e.
Its Bell columns are labeled by the original displacement labels. -/
def decoder : unitary (Matrix G G ℂ) :=
  ⟨Matrix.of (fun x a => amplitude W a (e.symm x)),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext a b : 1
    change (∑ x,star (amplitude W a (e.symm x))*amplitude W b (e.symm x))=_
    rw [e.symm.sum_comp (fun x => star (amplitude W a x)*amplitude W b x)]
    let r : ℝ := Real.sqrt (1 / (Fintype.card d : ℝ))
    have rr : r*r=1/(Fintype.card d:ℝ) := Real.mul_self_sqrt (by positivity)
    have term (x) : star (amplitude W a x)*amplitude W b x = ((r*r:ℝ):ℂ)*
        (star (Flagged.bellAmplitude (W a) x)*Flagged.bellAmplitude (W b) x) := by
      simp [amplitude,r,mul_left_comm,mul_comm,mul_assoc]
    simp_rw [term]
    rw [←Finset.mul_sum,Flagged.bell_overlap,orth,rr,Matrix.one_apply]
    split <;> simp [Fintype.card_ne_zero]⟩

end Nonadditivity.BellColumns

end
end

section

/- CapacityGap.SubsetCapacity -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

/-- A uniform classical flag F and an independent uniform hidden sample Y. -/
def pairChannel {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    (A : F → Y → unitary (Matrix d d ℂ)) : KrausChannel d (F × d) (F × Y) :=
  Flagged.channel (prob (F × Y)) (fun _ => by dsimp [prob]; positivity) (prob_sum _) (fun k => A k.1 k.2) Prod.fst

end Nonadditivity.SubsetCapacity

end
end

section

/- CapacityGap.Dilation -/
noncomputable section
namespace Nonadditivity.Dilation

open Channels
open scoped Matrix

variable {p h : ℕ} [Fact p.Prime]

/-- Each hidden index selects one of the first \(h\) multiples of its public
multiplier, starting with zero. -/
def word {ι : Type*} (A : ι → (ZMod p)ˣ) (r : ι → Fin h) : ι → ZMod p :=
  fun i => (A i : ZMod p) * ((r i).val : ZMod p)

/-- The dilation channel samples its multiplier and its hidden interval
index independently at each site. Only the multipliers appear in the output. -/
def partner {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    [Nonempty d] (hh : 0 < h) (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → (ZMod p)ˣ) × d) ((ι → (ZMod p)ˣ) × (ι → Fin h)) := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact SubsetCapacity.pairChannel (fun A r => BellOutput.conjugateUnitary (U (word A r)))

/-- Conditional Fourier coefficient at one site of the dilation channel. -/
def coefficient (h : ℕ) (a : (ZMod p)ˣ) (v : ZMod p) : ℂ :=
  (∑ r : Fin h, ZMod.stdAddChar (v * ((a : ZMod p) * (r.val : ZMod p)))) / (h : ℂ)

end Nonadditivity.Dilation

end
end

section

/- CapacityGap.DilationMoment -/
noncomputable section
namespace Nonadditivity.Dilation

open Finset
open scoped ComplexConjugate Matrix

variable {p h : ℕ} [Fact p.Prime]

@[simp] theorem coefficient_zero (hh : 0 < h) (a : (ZMod p)ˣ) :
    coefficient h a 0 = 1 := by
  simp [coefficient, hh.ne']

private theorem conjugate_character (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem character_orthogonality (hhp : h ≤ p) (v : ZMod p) (hv : v ≠ 0)
    (i j : Fin h) :
    (∑ a : ZMod p, ZMod.stdAddChar (v * (a * (i.val : ZMod p))) *
      conj (ZMod.stdAddChar (v * (a * (j.val : ZMod p))))) =
      if j = i then (p : ℂ) else 0 := by
  have diff (a : ZMod p) :
      v * (a * (i.val : ZMod p)) + -(v * (a * (j.val : ZMod p))) =
        a * (v * ((i.val : ZMod p) - (j.val : ZMod p))) := by ring
  simp_rw [conjugate_character, ← AddChar.map_add_eq_mul, diff]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  have casts : (i.val : ZMod p) = (j.val : ZMod p) ↔ i = j := by
    refine ⟨fun eq => Fin.ext ?_, fun eq => congrArg (fun k : Fin h => (k.val : ZMod p)) eq⟩
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hhp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hhp)] using congrArg ZMod.val eq
  simp [hv, sub_eq_zero, casts, eq_comm]

/-- Averaging the conditional squared Fourier coefficient over the actual
public multipliers gives the same attenuation at every nonzero frequency. -/
theorem fourier_attenuation (hh : 0 < h) (hhp : h ≤ p) (v : ZMod p) (hv : v ≠ 0) :
    (∑ a : (ZMod p)ˣ, Complex.normSq (coefficient h a v)) /
        (Fintype.card (ZMod p)ˣ : ℝ) = ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1)) := by
  classical
  let f (a : ZMod p) := ∑ i : Fin h, ZMod.stdAddChar (v * (a * (i.val : ZMod p)))
  have complete : (∑ a : ZMod p, Complex.normSq (f a)) = (h : ℝ) * p := by
    apply Complex.ofReal_injective
    push_cast
    simp only [f, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))),
      character_orthogonality hhp v hv]
    simp
  have units_sum : (∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) =
      ∑ a : {a : ZMod p // a ≠ 0}, Complex.normSq (f a.val) :=
    unitsEquivNeZero.sum_comp (fun a : {a : ZMod p // a ≠ 0} => Complex.normSq (f a.val))
  have remove_zero := Fintype.sum_eq_add_sum_subtype_ne (fun a => Complex.normSq (f a)) 0
  have at_zero : f 0 = (h : ℂ) := by simp [f]
  rw [complete, at_zero, Complex.normSq_natCast, ← units_sum] at remove_zero
  have unit_value : (∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) =
      (h : ℝ) * p - h^2 := by linarith only [remove_zero]
  simp only [coefficient, Complex.normSq_div, Complex.normSq_natCast, ← Finset.sum_div]
  change ((∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) / _) / _ = _
  rw [unit_value, Fintype.card_units, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  have nh : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have np : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  push_cast
  field_simp

/-- Independent public multipliers attenuate a word by one factor for each
nonzero frequency coordinate. -/
theorem independent_multipliers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hh : 0 < h) (hhp : h ≤ p) (v : ι → ZMod p) :
    (∑ A : ι → (ZMod p)ˣ, ∏ i,
      Complex.normSq (coefficient h (A i) (v i)) / (Fintype.card (ZMod p)ˣ : ℝ)) =
    (((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))) ^
      (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  classical
  let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
  have site (k : ZMod p) :
      (∑ a : (ZMod p)ˣ, Complex.normSq (coefficient h a k) /
        (Fintype.card (ZMod p)ˣ : ℝ)) = if k ≠ 0 then u else 1 := by
    rw [← Finset.sum_div]
    by_cases hk : k = 0
    · simp [hk, coefficient_zero hh]
    · simpa only [if_pos hk, u] using! fourier_attenuation hh hhp k hk
  rw [← Fintype.prod_sum (fun i (a : (ZMod p)ˣ) =>
    Complex.normSq (coefficient h a (v i)) / (Fintype.card (ZMod p)ˣ : ℝ))]
  simp_rw [site]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

end Nonadditivity.Dilation

end
end

section

/- CapacityGap.NonadditiveRealization -/
noncomputable section
namespace Nonadditivity.Dilation
open CoreTensor Channels
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))

theorem word_card (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    Fintype.card (Fin m → ZMod p) = Fintype.card (Fin (p^(m/2))) * Fintype.card (Fin (p^(m/2))) := by
  obtain ⟨k, hk⟩ := hm
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  congr 1
  omega

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (two : (2 : ZMod p) ≠ 0) (X : Representation B d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)

end Nonadditivity.Dilation

end
end

section

/- CapacityGap.DeterministicChannelsDilation -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset PhysicalSprinkling BlockCoordinates
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

private def blockUnitary (U : Fin n → unitary (Matrix d d ℂ)) :
    unitary (Matrix (Fin n → d) (Fin n → d) ℂ) :=
  ⟨Moment.blockTensor (fun i => (U i).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, tensor_adjoint, BlockWeyl.tensor_mul]
    simpa only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self] using!
      (tensor_one (n := n) (d := d))⟩

theorem character_sum (v : Fin n → ZMod p) :
    ∏ i, ZMod.stdAddChar (v i) = ZMod.stdAddChar (∑ i, v i) := by
  have h (s : Finset (Fin n)) :
      ∏ i ∈ s, ZMod.stdAddChar (v i) = ZMod.stdAddChar (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]
  exact h univ

/-- The product Weyl system, with independent local commutation forms and
the usual coordinate-wise dual displacement and phase action. -/
def productSystem (S : Fin n → System p m d) : System p (n*m) (Fin n → d) where
  U y := blockUnitary (fun i => (S i).U (blocks n m y i))
  W v := Moment.blockTensor (fun i => (S i).W (blocks n m v i))
  card := by
    by_cases hz : n = 0
    · simp [hz]
    · have hd := (S ⟨0, by omega⟩).card
      rw [Fintype.card_congr (blocks (p := p) n m).toEquiv]
      simp only [Fintype.card_fun, Fintype.card_fin] at hd ⊢
      rw [hd, ← pow_mul, ← pow_mul, Nat.mul_comm]
  orth v w := by
    rw [tensor_adjoint, BlockWeyl.tensor_mul, tensor_trace]
    simp_rw [fun i => (S i).orth]
    by_cases hvw : v = w
    · simp [hvw]
    · obtain ⟨j,hj⟩ : ∃ j, blocks n m v j ≠ blocks n m w j := by
        by_contra! q
        exact hvw ((blocks n m).injective (funext q))
      rw [if_neg hvw]
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  conj y v := by
    change (Moment.blockTensor _)ᴴ * Moment.blockTensor _ * Moment.blockTensor _ = _
    rw [tensor_adjoint, BlockWeyl.tensor_mul, BlockWeyl.tensor_mul]
    simp_rw [fun i => (S i).conj]
    rw [tensor_scaled, character_sum, SprinklingChart.dot_blocks]
  mul y z := by
    choose c hc heq using fun i => (S i).mul (blocks n m y i) (blocks n m z i)
    refine ⟨∏ i, c i, by simp [map_prod, hc], ?_⟩
    change Moment.blockTensor _ * Moment.blockTensor _ = _
    rw [BlockWeyl.tensor_mul]
    simp_rw [heq]
    rw [tensor_scaled]
    rfl

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.DeterministicChannelsForm -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open DeterministicEntropy.Geometry CoreTensor BlockCoordinates Finset
open scoped Matrix
variable {p n m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]
local notation "V" => Fin m → ZMod p

/-- Multiplication, adjoints, and traces of the tensor Weyl representation for
a block matrix with possibly different alternating blocks. -/
def manyRepresentation (B : Fin n → LinearMap.BilinForm (ZMod p) V)
    (X : ∀ j, Representation (B j) d) :
    Representation (DeterministicEntropy.Geometry.form B) (Fin n → d) where
  W v := Moment.blockTensor (fun j => (X j).W (blocks n m v j))
  zero := by simp only [map_zero, Pi.zero_apply, fun j => (X j).zero, tensor_one]
  mul v w := by
    rw [BlockWeyl.tensor_mul]
    simp_rw [fun j => (X j).mul]
    rw [tensor_scaled, character_sum, DeterministicEntropy.Geometry.form_apply,
      Finset.sum_div, map_add]
    rfl
  adjoint v := by
    rw [tensor_adjoint, map_neg]
    change Moment.blockTensor (fun j => (X j).W (-(blocks n m v j))) = _
    simp_rw [fun j => (X j).adjoint]
  trace v := by
    rw [tensor_trace]
    simp_rw [fun j => (X j).trace]
    by_cases he : v = 0
    · simp [he]
    · have h : ∃ j, blocks n m v j ≠ 0 := by
        by_contra! hh
        exact he ((blocks n m).injective ((funext hh).trans (map_zero _).symm))
      obtain ⟨j,hj⟩ := h
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem many_dual (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (y : Fin (n*m) → ZMod p) :
    blocks n m (DualMask.dual (DeterministicEntropy.Geometry.form B)
      (DeterministicEntropy.Geometry.nondegenerate B ha hn) y) =
      fun j => DualMask.dual (B j) (hn j) (blocks n m y j) := by
  let M := DeterministicEntropy.Geometry.form B
  let nondeg := DeterministicEntropy.Geometry.nondegenerate B ha hn
  let v := fun j => DualMask.dual (B j) (hn j) (blocks n m y j)
  suffices DualMask.dual M nondeg y = (blocks n m).symm v by
    rw [this, LinearEquiv.apply_symm_apply]
  apply (M.toDual nondeg).injective
  apply LinearMap.ext
  intro z
  change M (DualMask.dual M nondeg y) z = M ((blocks n m).symm v) z
  rw [DualMask.pairing, SprinklingChart.dot_blocks, DeterministicEntropy.Geometry.form_apply,
    LinearEquiv.apply_symm_apply]
  exact Finset.sum_congr rfl (fun j _ => (DualMask.pairing _ _ _ _).symm)

/-- The product representation's dual displacement is exactly the physical
tensor of the block displacements, including their phases. -/
theorem many_displacement_eq [Nonempty d]
    (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (X : ∀ j, Representation (B j) d)
    (y : Fin (n*m) → ZMod p) :
    (DualMask.displacement (DeterministicEntropy.Geometry.form B)
      (DeterministicEntropy.Geometry.alt B ha) (DeterministicEntropy.Geometry.nondegenerate B ha hn)
      (manyRepresentation B X) y : Matrix _ _ ℂ) =
      Moment.blockTensor (fun j => (DualMask.displacement (B j) (ha j) (hn j) (X j)
        (blocks n m y j) : Matrix d d ℂ)) := by
  change Moment.blockTensor _ = _
  dsimp only [manyRepresentation, DualMask.displacement]
  rw [map_neg, many_dual B ha hn]
  rfl

/-- The same physical system can be passed to the heterogeneous entropy trial
or directly to the tensor-product Kraus converse. Both its test basis and
its noise unitaries agree, including the dual noise coordinates. -/
theorem many_system_eq [Nonempty d]
    (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (X : ∀ j, Representation (B j) d)
    (two : (2:ZMod p) ≠ 0) (hd : Fintype.card V = Fintype.card d * Fintype.card d) :
    SprinklingChart.system (DeterministicEntropy.Geometry.form B) (DeterministicEntropy.Geometry.alt B ha)
      (DeterministicEntropy.Geometry.nondegenerate B ha hn) two (manyRepresentation B X)
      (cardinality n hd) =
    productSystem (fun j => SprinklingChart.system (B j) (ha j) (hn j) two (X j) hd) := by
  have same {S T : PhysicalSprinkling.System p (n*m) (Fin n → d)}
      (unitaries : S.U = T.U) (weyls : S.W = T.W) : S = T := by
    cases S; cases T; congr
  apply same
  rotate_left
  · rfl
  funext y
  apply Subtype.ext
  exact many_displacement_eq B ha hn X y

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.NonadditiveEntropyOrbit -/
noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]

/-- A unitary error basis indexed by a finite label set, including its
dimension and unnormalized trace inner products. -/
structure ErrorBasis (d G : Type*) [Fintype d] [DecidableEq d] [DecidableEq G] where
  U : G → unitary (Matrix d d ℂ)
  index : d × d ≃ G
  orth : ∀ a b, ((U a : Matrix d d ℂ)ᴴ * (U b : Matrix d d ℂ)).trace =
    if a = b then (Fintype.card d : ℂ) else 0

namespace ErrorBasis

omit [Nonempty G] in
private theorem rows (B : ErrorBasis d G) (i j k l : d) :
    ∑ a, (B.U a : Matrix d d ℂ) i k * star ((B.U a : Matrix d d ℂ) j l) =
      if i = j ∧ k = l then (Fintype.card d : ℂ) else 0 := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  let D := BellColumns.decoder W B.orth B.index
  let c := Real.sqrt (1 / (Fintype.card d : ℝ))
  have scalar : (c : ℂ) * (c : ℂ) = ((Fintype.card d : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have eq := congrArg (fun X : Matrix G G ℂ => X (B.index (i,k)) (B.index (j,l)))
    (Unitary.coe_mul_star_self D)
  change (∑ a, (D : Matrix G G ℂ) (B.index (i,k)) a *
    star ((D : Matrix G G ℂ) (B.index (j,l)) a)) = _ at eq
  simp only [D, BellColumns.decoder, Matrix.of_apply, Equiv.symm_apply_apply, BellColumns.amplitude,
    Pi.smul_apply, Flagged.bellAmplitude, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at eq
  have term (a : G) : ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ)) =
      ((Fintype.card d : ℂ))⁻¹ * (W a i k * conj (W a j l)) := by rw [← scalar]; ring
  change (∑ a, ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ))) = _ at eq
  simp_rw [term] at eq
  rw [← Finset.mul_sum] at eq
  have nonzero : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [← mul_assoc, nonzero, mul_ite] using! congrArg ((Fintype.card d : ℂ) * ·) eq

/-- Twirling any input over the error basis produces the maximally mixed state. -/
theorem orbit_average (B : ErrorBasis d G) (ρ : DensityMatrix d) :
    DensityMatrix.mixture (fun _ : G => 1 / (Fintype.card G : ℝ)) (fun _ => by positivity)
      (by simp [Fintype.card_ne_zero]) (fun a => ρ.unitaryConjugate (B.U a)) = maximallyMixed d := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  have sum (i j : d) :
      (∑ a, (W a * ρ.matrix * (W a)ᴴ) i j) =
        if i = j then (Fintype.card d : ℂ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    calc
      _ = ∑ l, ∑ k, ρ.matrix k l * (∑ a, W a i k * star (W a j l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        simp_rw [show ∀ i j k l, (∑ a, W a i k * star (W a j l)) = _ from B.rows]
        by_cases h : i = j
        · simp only [h, true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ← Finset.sum_mul]
          rw [show (∑ i, ρ.matrix i i) = 1 from ρ.normalized, one_mul]
        · simp [h]
  have card : (Fintype.card G : ℂ) = (Fintype.card d : ℂ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod, pow_two] using! (Fintype.card_congr B.index).symm :
      Fintype.card G = Fintype.card d ^ 2)
  apply DensityMatrix.ext
  ext i j : 1
  change (∑ a, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
      (W a * ρ.matrix * (W a)ᴴ)) i j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum, maximallyMixed,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Matrix.one_apply, card]
  split_ifs <;> simp [Fintype.card_ne_zero, pow_two]

def tensor (B : ErrorBasis d G) (C : ErrorBasis e H) : ErrorBasis (d × e) (G × H) where
  U a := BellTensor.tensorUnitary (B.U a.1) (C.U a.2)
  index := (Equiv.prodProdProdComm d e d e).trans (B.index.prodCongr C.index)
  orth := by
    rintro ⟨a,b⟩ ⟨c,f⟩
    change (((B.U a : Matrix d d ℂ) ⊗ₖ (C.U b : Matrix e e ℂ))ᴴ *
      ((B.U c : Matrix d d ℂ) ⊗ₖ (C.U f : Matrix e e ℂ))).trace = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      B.orth, C.orth]
    by_cases h : a = c <;> by_cases h' : b = f <;> simp [h, h']

end ErrorBasis

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]

end Nonadditivity.NonadditiveEntropy

end
end

section

/- CapacityGap.WideAdmissibleSize -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open Dilation DeterministicCatalogue QualitativeParameters

/-- At this width, the stronger norm test implies the all-blocklength single
moment bound, and its error is already smaller than half the mask margin. -/
theorem wide_form_size {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) (size : p^16 ≤ m) :
    2*sharpHalfWidth p ≤ m ∧ 4*Real.log p/Real.sqrt m ≤ (m:ℝ)^(-(1/8:ℝ)) ∧
    (m:ℝ)^(-(1/8:ℝ)) ≤ Real.log 2/(2*(p:ℝ))/2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp := Real.log_le_sub_one_of_pos hp
  have p8 : (8:ℝ) ≤ p := by linarith only [lp,big]
  have pm : (p:ℝ)^16 ≤ m := by exact_mod_cast size
  have mp : (0:ℝ) < m := (pow_pos hp 16).trans_le pm
  have room : p^2 < p^16 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by decide)
  refine ⟨(wide_width_range big).1.trans (by omega),?_,?_⟩
  · have scale := Real.rpow_le_rpow (pow_nonneg hp.le 16) pm (by norm_num : (0:ℝ)≤3/8)
    rw [←Real.rpow_natCast_mul hp.le] at scale
    norm_num at scale
    have h6 := pow_le_pow_right₀ (by linarith : (1:ℝ)≤p) (by decide : 2≤6)
    have coeff : 4*Real.log p ≤ (m:ℝ)^(3/8:ℝ) := by
      apply le_trans _ scale
      nlinarith only [lp,h6,sq_nonneg ((p:ℝ)-2)]
    apply (div_le_div_of_nonneg_right coeff (Real.sqrt_nonneg (m:ℝ))).trans_eq
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub mp]
    norm_num
  · have scale := Real.rpow_le_rpow (pow_nonneg hp.le 16) pm (by norm_num : (0:ℝ)≤1/8)
    rw [←Real.rpow_natCast_mul hp.le] at scale
    norm_num at scale
    rw [Real.rpow_neg mp.le]
    apply (inv_anti₀ (pow_pos hp 2) scale).trans
    rw [←one_div,div_div,div_le_div_iff₀ (pow_pos hp 2) (by positivity)]
    have c : 4 ≤ Real.log 2*(p:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left p8 (Real.log_pos one_lt_two).le, Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right c hp.le]

end Nonadditivity.NonadditiveAdmissibility

end
end


