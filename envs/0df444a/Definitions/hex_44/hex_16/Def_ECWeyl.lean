-- Prove2me | Definitions.hex_44.hex_16.Def_ECWeyl
-- name    : ECWeyl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:39:05.751675+00:00
-- url     : https://prove2.me/theorems/44165001-c820-59b1-ac9a-d6618b4c4318
-- title:
--   The two ordered products of Weyl channels
-- statement:
--   Each form in the catalogue specifies a Weyl representation on the prescribed input space. The two ordered products have the required dimensions. Input, environment, and output permutations identify the iterated Kraus tables without restricting the states sent across repeated uses.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.Operational, CapacityGap.Flagged, CapacityGap.PhysicalWeyl, CapacityGap.NonadditiveRealization, CapacityGap.NonadditiveSeparation. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_f8.hex_dd.Def_ECOrder
import Definitions.hex_0c.hex_38.Def_DVDilation
import Mathlib.Data.List.OfFn

/- CapacityGap.Operational -/
section
noncomputable section

namespace Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology

/-- Parallel composition of the two underlying finite Kraus channels. -/
def tensorChannel (T S : FiniteQuantumChannel) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)

/-- One use of the blocked channel means `n+1` ordinary uses. -/
def blockChannel (T : FiniteQuantumChannel) (n : ℕ) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (positiveTensorPower T.channel n)

end Nonadditivity.Operational
end
end

/- CapacityGap.Flagged -/
section
noncomputable section

open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace Nonadditivity.Flagged

open Channels

variable {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]

section Manuscript

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first displacement channel. Each site reports a Bernoulli mask bit.
A retained site has zero displacement. At all other sites a uniform symbol
is used. The auxiliary symbol drawn at retained sites is discarded. -/
def maskChannel {p : ℕ} [NeZero p] (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → Bool) × d) (ι → Bool × ZMod p) :=
  independentChannel
    (fun k : Bool × ZMod p => (if k.1 then r else 1-r) / (p : ℝ))
    (fun k => div_nonneg (by split <;> linarith) (Nat.cast_nonneg _))
    (by
      have h : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
      simp [Fintype.sum_prod_type, ZMod.card, h, div_eq_mul_inv, mul_left_comm]
      field_simp
      ring)
    Prod.fst (fun k => if k.1 then 0 else k.2) U
end Manuscript

end Nonadditivity.Flagged
end
end

/- CapacityGap.PhysicalWeyl -/
section
/-! Half-dimensional Weyl representations via a maximal isotropic subspace. -/
noncomputable section
namespace Nonadditivity.PhysicalWeyl

open Finset Submodule
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod p) E]
/-- The actual independent upper-triangular form has a physical Weyl
representation of dimension p^(m/2) with the prescribed operations. -/
theorem exists_for_form {m : ℕ} (J : RandomForm.UpperPairs (Fin m) → ZMod p)
    (h₂ : (2:ZMod p)≠0) (hn : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) :
    ∃ R : Submodule (ZMod p) (Fin m → ZMod p), Fintype.card R = p^(m/2) ∧
      ∃ W : (Fin m → ZMod p) → Matrix R R ℂ, W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar (RandomForm.alternating J v w / 2) • W (v+w)) ∧
      (∀ v, W (-v)=(W v)ᴴ) ∧
      (∀ v, (W v).trace = if v=0 then (Fintype.card R : ℂ) else 0) := by
  classical
  have ha := ChartCore.matrix_isAlt J h₂
  have hn' : (ChartCore.matrix J).toBilin'.SeparatingLeft := by
    intro v h
    exact LinearMap.ker_eq_bot'.mp hn v (LinearMap.ext h)
  obtain ⟨R,hR,W,hz,hm,hadj,htr⟩ := exists_representation _ ha
    (ha.isRefl.nondegenerate_iff_separatingLeft.mpr hn') h₂
  simp only [Module.finrank_pi,Fintype.card_fin] at hR
  refine ⟨R,?_,W,hz,?_,hadj,htr⟩
  · rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]
    congr 1
    omega
  · simpa only [alternating_eq] using hm

end Nonadditivity.PhysicalWeyl
end
end

/- CapacityGap.NonadditiveRealization -/
section
noncomputable section
namespace Nonadditivity.Dilation
open CoreTensor Channels
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))

/-- Transport the Weyl representation to the specified finite input basis. -/
theorem finite_representation (J : RandomForm.UpperPairs (Fin m) → ZMod p)
    (two : (2 : ZMod p) ≠ 0) (regular : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) :
    Nonempty (Representation (ChartCore.matrix J).toBilin' D) := by
  classical
  obtain ⟨R, dim, W, zero, mul, adj, tr⟩ := PhysicalWeyl.exists_for_form J two regular
  let e : R ≃ D := Fintype.equivFinOfCardEq dim
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  refine ⟨⟨fun v => E (W v), ?_, ?_, ?_, ?_⟩⟩
  · change E (W 0) = 1
    rw [zero, map_one]
  · intro v w
    rw [← map_mul, mul, map_smul, PhysicalWeyl.alternating_eq]
  · intro v
    change E (W (-v)) = (E (W v))ᴴ
    rw [adj]
    rfl
  · intro v
    rw [Matrix.trace_map, tr, Fintype.card_congr e]

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (two : (2 : ZMod p) ≠ 0) (X : Representation B d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)

omit [Nonempty d] in
/-- The dual-labeled noise displacements form an orthogonal error basis. -/
theorem displacement_orthogonal (a b : V) :
    ((DualMask.displacement B ha hn X a : Matrix d d ℂ)ᴴ * DualMask.displacement B ha hn X b).trace =
      if a=b then (Fintype.card d : ℂ) else 0 := by
  let v := DualMask.dual B hn
  change ((X.W (-v a))ᴴ * X.W (-v b)).trace = _
  rw [WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace]
  simp only [neg_inj, v.injective.eq_iff, eq_comm]

end Nonadditivity.Dilation
end
end

/- CapacityGap.NonadditiveSeparation -/
section
noncomputable section
namespace Nonadditivity.Dilation
open ActualConsequences Channels RegularizedHolevo

/-- Joint input and output dimensions, counting all reported flags. -/
theorem register_dimensions (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    let d := Fin (p^(m/2))
    Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × ((Fin m → (ZMod p)ˣ) × d)) =
        (2*p*(p-1))^m := by
  obtain ⟨k, hk⟩ := hm
  have half : m/2 + m/2 = m := by omega
  have quantum : p^(m/2) * p^(m/2) = p^m := by rw [← pow_add, half]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, ZMod.card_units]
  refine ⟨quantum, ?_⟩
  rw [mul_pow, mul_pow, ← quantum]
  ac_rfl
end Nonadditivity.Dilation
end
end

/- CapacityGap.DeterministicChannels -/
section
/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational

/-- An even block, including its deterministic commutation matrix. -/
structure WeylBlock (p : ℕ) [Fact p.Prime] where
  half : ℕ
  form : Form (ZMod p) (2 * half)

variable {p : ℕ} [Fact p.Prime]

namespace WeylBlock

abbrev size (a : WeylBlock p) := 2 * a.half
abbrev bilinear (a : WeylBlock p) := (ChartCore.matrix (upper p a.form)).toBilin'

theorem nondegenerate (a : WeylBlock p) : a.bilinear.Nondegenerate := by
  apply Matrix.nondegenerate_toBilin'_iff.mpr
  exact Matrix.nondegenerate_of_det_ne_zero (by simpa using a.form.property.2)

def weyl (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  Classical.choice (Dilation.finite_representation (upper p a.form) two a.nondegenerate.ker_eq_bot)

abbrev unitaryFamily (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  DualMask.displacement a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate (a.weyl two)

/-- The chosen Weyl table and its dual-labeled physical displacements. -/
def system (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :
    PhysicalSprinkling.System p a.size (Fin (p ^ (a.size / 2))) :=
  SprinklingChart.system a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate two
    (a.weyl two) (Dilation.word_card p a.size ⟨a.half, by simp [size, two_mul]⟩)

/-- These two physical channels share the realization of exactly the listed block. -/
def mask (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :=
  FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi (a.unitaryFamily two))

def dilation (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  FiniteQuantumChannel.ofKraus (Dilation.partner
    (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (a.unitaryFamily two))

theorem block_dimensions (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := a.mask two l lo hi
    let Q := a.dilation two
    Fintype.card (P.Input × Q.Input) = p ^ a.size ∧
      Fintype.card (P.Output × Q.Output) = (2 * p * (p - 1)) ^ a.size :=
  Dilation.register_dimensions p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩

end WeylBlock

/-- Tensor product in list order; the empty product is the one-dimensional channel. -/
def channelProduct : List FiniteQuantumChannel → FiniteQuantumChannel
  | [] => FiniteQuantumChannel.ofKraus (KrausChannel.identity (ι := Unit))
  | P :: tail => tensorChannel P (channelProduct tail)

/-- Mask and dilation channels for an ordered list of possibly different
catalogue forms. Repeated forms and the symplectic padding are ordinary factors. -/
def maskProduct (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :=
  channelProduct (xs.map (fun a => a.mask two l lo hi))

def dilationProduct (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0) :=
  channelProduct (xs.map (fun a => a.dilation two))

theorem product_dimensions (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := maskProduct xs two l lo hi
    let Q := dilationProduct xs two
    Fintype.card (P.Input × Q.Input) = p ^ (xs.map WeylBlock.size).sum ∧
      Fintype.card (P.Output × Q.Output) = (2 * p * (p - 1)) ^ (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil =>
    change Fintype.card (Unit × Unit) = p ^ 0 ∧ Fintype.card (Unit × Unit) = _ ^ 0
    rw [pow_zero, pow_zero]
    decide
  | cons x xs ih =>
    obtain ⟨hi₁, ho₁⟩ := x.block_dimensions two l lo hi
    obtain ⟨hi₂, ho₂⟩ := ih
    let A := x.mask two l lo hi
    let B := maskProduct xs two l lo hi
    let C := x.dilation two
    let D := dilationProduct xs two
    change Fintype.card ((A.Input × B.Input) × (C.Input × D.Input)) = _ ∧
      Fintype.card ((A.Output × B.Output) × (C.Output × D.Output)) = _
    simp only [List.map_cons, List.sum_cons, pow_add]
    constructor
    · rw [Fintype.card_congr (Equiv.prodProdProdComm A.Input B.Input C.Input D.Input),
        Fintype.card_prod, hi₁, hi₂]
    · rw [Fintype.card_congr (Equiv.prodProdProdComm A.Output B.Output C.Output D.Output),
        Fintype.card_prod, ho₁, ho₂]

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.DeterministicChannelsPartition -/
section
/-! Splitting the deterministic product into good and exceptional factors for
analysis. The order and membership of the original catalogue are arbitrary. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

/-- A simultaneous relabeling of the input, output, and environment bases. -/
structure Relabel (T S : FiniteQuantumChannel) where
  i : T.Input ≃ S.Input
  o : T.Output ≃ S.Output
  k : T.Environment ≃ S.Environment
  entries : ∀ u a b, T.channel.kraus u a b = S.channel.kraus (k u) (o a) (i b)

namespace Relabel

private def refl (T : FiniteQuantumChannel) : Relabel T T :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩

private def trans {A B C : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel B C) :
    Relabel A C :=
  ⟨e.i.trans f.i, e.o.trans f.o, e.k.trans f.k,
    fun u a b => (e.entries u a b).trans (f.entries _ _ _)⟩

private def prod {A B C D : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel C D) :
    Relabel (tensorChannel A C) (tensorChannel B D) where
  i := e.i.prodCongr f.i
  o := e.o.prodCongr f.o
  k := e.k.prodCongr f.k
  entries u a b := congrArg₂ (· * ·) (e.entries u.1 a.1 b.1) (f.entries u.2 a.2 b.2)

private def groupLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel (tensorChannel A B) C) :=
  ⟨(Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm,
    fun _ _ _ => (mul_assoc _ _ _).symm⟩

private def swapFirstTwo (α β γ : Type) : α × β × γ ≃ β × α × γ where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel B (tensorChannel A C)) :=
  ⟨swapFirstTwo _ _ _, swapFirstTwo _ _ _, swapFirstTwo _ _ _,
    fun _ _ _ => mul_left_comm _ _ _⟩

private def unitSplit :
    Relabel (channelProduct []) (tensorChannel (channelProduct []) (channelProduct [])) where
  i := (Equiv.uniqueProd Unit Unit).symm
  o := (Equiv.uniqueProd Unit Unit).symm
  k := (Equiv.uniqueProd Unit Unit).symm
  entries u a b := by
    cases u; cases a; cases b
    change (1 : ℂ) = 1 * 1
    simp

theorem chi_eq {T S : FiniteQuantumChannel} (e : Relabel T S) : T.chi = S.chi := by
  change T.channel.holevoBits = S.channel.holevoBits
  rw [← KrausChannel.holevoBits_reindex T.channel e.i e.o]
  apply KrausChannel.holevoBits_eq_of_map_eq
  intro X
  symm
  apply KrausChannel.map_eq_of_kraus_equiv _ _ e.k
  intro u
  ext a b
  exact (e.entries (e.k.symm u) (e.o.symm a) (e.i.symm b) |>.trans
    (by simp)).symm

def power {T S : FiniteQuantumChannel} (e : Relabel T S) :
    (n : ℕ) → Relabel (blockChannel T n) (blockChannel S n)
  | 0 => e
  | n + 1 => (power e n).prod e

theorem normalized_eq {T S : FiniteQuantumChannel} (e : Relabel T S) (n : ℕ) :
    normalizedPowerHolevo T.channel n = normalizedPowerHolevo S.channel n :=
  congrArg (fun z : ℝ => z / ((n+1 : ℕ) : ℝ)) ((e.power n).chi_eq)

theorem capacity_eq {T S : FiniteQuantumChannel} (e : Relabel T S) :
    T.regularizedHolevo = S.regularizedHolevo := by
  unfold FiniteQuantumChannel.regularizedHolevo
  rw [show normalizedPowerHolevo T.channel = normalizedPowerHolevo S.channel from
    funext e.normalized_eq]

end Relabel

private def partitionProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Relabel (channelProduct (xs.map f))
      (tensorChannel (channelProduct ((xs.filter bad).map f))
        (channelProduct ((xs.filter (fun x => !bad x)).map f)))
  | [] => Relabel.unitSplit
  | x :: xs => by
    let B := channelProduct ((xs.filter bad).map f)
    let G := channelProduct ((xs.filter (fun y => !bad y)).map f)
    let e := (Relabel.refl (f x)).prod (partitionProduct f bad xs)
    cases h : bad x with
    | false => simpa only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using! e.trans (Relabel.swapLeft (f x) B G)
    | true => simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using! e.trans (Relabel.groupLeft (f x) B G)
end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.DeterministicCatalogueChannels -/
section
/-! Actual channel products in the fixed coordinate order of the entry oracle. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset ActualConsequences Channels Operational RegularizedHolevo
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- The order is independent of every goodness test: all ranks in each complete
cycle, then the standard two-coordinate padding pairs. -/
def orderedBlocks (p H : ℕ) [Fact p.Prime] : List (WeylBlock p) :=
  let h := halfWidth p H
  let oneCycle := List.ofFn (fun i : Fin (count p h) => WeylBlock.mk h (catalogue p h i))
  (List.replicate (copies p H) oneCycle).flatten ++
    List.replicate (paddingPairs p H) ⟨1,paddingForm p⟩

private theorem sum_weights (H : ℕ) (w : WeylBlock p → ℕ) :
    ((orderedBlocks p H).map w).sum =
      copies p H * ∑ k : Fin (count p (halfWidth p H)), w ⟨halfWidth p H,catalogue p _ k⟩ +
      paddingPairs p H * w ⟨1,paddingForm p⟩ := by
  simp [orderedBlocks, List.map_flatten, List.sum_flatten, List.sum_replicate, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

theorem ordered_size (p H : ℕ) [Fact p.Prime] :
    ((orderedBlocks p H).map WeylBlock.size).sum = 2*H := by
  rw [sum_weights]
  simpa [WeylBlock.size, Nat.mul_assoc] using size p H

theorem ordered_dimensions (p H : ℕ) [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let X := orderedBlocks p H
    let P := maskProduct X two l lo hi
    let Q := dilationProduct X two
    Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
      Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H) := by
  simpa only [ordered_size] using product_dimensions (orderedBlocks p H) two l lo hi

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.ChartPresentation -/
section
/-! The finite physical chart in the index types of the strict-shortfall challenge. -/
noncomputable section
namespace Nonadditivity.ChartPresentation
open Entropy Channels LocalChart
open scoped Matrix Classical

/-- Reindex both rows and columns of a unitary by the same equivalence. -/
def relabel {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (u : d ≃ e) (A : unitary (Matrix d d ℂ)) : unitary (Matrix e e ℂ) :=
  ⟨Matrix.reindex u u (A : Matrix d d ℂ),by
    apply Unitary.mem_iff.mpr
    change ((A:Matrix d d ℂ).submatrix u.symm u.symm)ᴴ * (A:Matrix d d ℂ).submatrix u.symm u.symm = 1 ∧
      (A:Matrix d d ℂ).submatrix u.symm u.symm * ((A:Matrix d d ℂ).submatrix u.symm u.symm)ᴴ=1
    have a : (A:Matrix d d ℂ)ᴴ*A=1 := Unitary.coe_star_mul_self A
    have b : (A:Matrix d d ℂ)*(A:Matrix d d ℂ)ᴴ=1 := Unitary.coe_mul_star_self A
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,a,b,Matrix.submatrix_one_equiv,and_self]⟩

/-- Uniform random-unitary outputs intertwine exactly under independent
relabelings of the Hilbert basis and of the random displacement word. -/
theorem uniform_relabel {d e G H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype G] [Nonempty G] [Fintype H] [Nonempty H] (u : d ≃ e) (f : G ≃ H)
    (A : G → unitary (Matrix d d ℂ)) (B : H → unitary (Matrix e e ℂ))
    (h : ∀ y : H, (B y : Matrix e e ℂ) = Matrix.reindex u u (A (f.symm y) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    (KrausChannel.uniformUnitary B).output (ρ.reindex u) =
      ((KrausChannel.uniformUnitary A).output ρ).reindex u := by
  let T := KrausChannel.uniformUnitary A
  let R := T.reindex u u
  let V := KrausChannel.uniformUnitary B
  have card := Fintype.card_congr f
  have kraus (y : H) : V.kraus y = R.kraus (f.symm y) := by
    change (Real.sqrt (1/(Fintype.card H:ℝ)):ℂ) • (B y : Matrix e e ℂ) =
      ((Real.sqrt (1/(Fintype.card G:ℝ)):ℂ) • (A (f.symm y) : Matrix d d ℂ)).submatrix u.symm u.symm
    rw [card,h]
    rfl
  apply DensityMatrix.ext
  exact (KrausChannel.map_eq_of_kraus_equiv R V f kraus _).trans (T.reindex_map u u ρ.matrix)

def reshape (D : Type*) (n m : ℕ) : (Fin (n*m) → D) ≃ (Fin n → Fin m → D) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := funext fun i => congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv x := by ext i j; simp only [Equiv.symm_apply_apply]

theorem weight {n m : ℕ} (l : ℝ) (b : Fin (n*m) → Bool) :
    Tilt.maskMass l b = ∏ j, ∏ i, if reshape Bool n m b j i then l else 1-l := by
  let f (i : Fin (n*m)) := if b i then l else 1-l
  change (∏ i, f i) = ∏ j, ∏ i, f (finProdFinEquiv (j,i))
  rw [←finProdFinEquiv.prod_comp f,Fintype.prod_prod_type]

end Nonadditivity.ChartPresentation
end
end

/- CapacityGap.DeterministicChannelsTable -/
section
/-! Kraus basis permutations for ordered lists and their positive tensor powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

variable {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {n : ℕ}

/-- Entries of an actual Kraus channel in the tensor product bases of its
local channels, whose Kraus matrices may vary from slot to slot. -/
structure ProductTable (T : FiniteQuantumChannel) (C : Fin n → KrausChannel I O K) where
  i : T.Input ≃ (Fin n → I)
  o : T.Output ≃ (Fin n → O)
  k : T.Environment ≃ (Fin n → K)
  entries : ∀ u a b, T.channel.kraus u a b =
    ∏ j, (C j).kraus (k u j) (o a j) (i b j)

private def joinBasis {A B : Type} (e : B ≃ (Fin n → A)) : A × B ≃ (Fin (n+1) → A) :=
  ((Equiv.refl A).prodCongr e).trans (Fin.consEquiv (fun _ : Fin (n+1) => A))

set_option backward.isDefEq.respectTransparency false in
private theorem consTable (C : Fin (n+1) → KrausChannel I O K) (T : FiniteQuantumChannel)
    (t : ProductTable T (fun j => C j.succ)) :
    Nonempty (ProductTable (tensorChannel (.ofKraus (C 0)) T) C) := by
  refine ⟨⟨joinBasis t.i, joinBasis t.o, joinBasis t.k, ?_⟩⟩
  rintro ⟨k,u⟩ ⟨a,v⟩ ⟨b,w⟩
  change (C 0).kraus k a b * T.channel.kraus u v w = _
  rw [t.entries, Fin.prod_univ_succ]
  congr 1

theorem table_list : ∀ {n : ℕ} (C : Fin n → KrausChannel I O K),
    Nonempty (ProductTable (channelProduct (List.ofFn (fun j => .ofKraus (C j)))) C)
  | 0, C => by
    rw [List.ofFn_zero]
    refine ⟨⟨Equiv.ofUnique Unit (Fin 0 → I), Equiv.ofUnique Unit (Fin 0 → O), Equiv.ofUnique Unit (Fin 0 → K), ?_⟩⟩
    intro u a b
    change (1 : Matrix Unit Unit ℂ) a b = _
    cases a; cases b; simp
  | _ + 1, C => by
    rw [List.ofFn_succ]
    exact consTable C _ (Classical.choice (table_list (fun j => C j.succ)))

private def expandBasis {B A : Type} (e : B ≃ (Fin n → A)) (r : ℕ) :
    PositiveTensorIndex B r ≃ (Fin ((r+1)*n) → A) :=
  ((TensorFlags.tuple B r).trans (Equiv.piCongrRight fun _ => e)).trans
    (ChartPresentation.reshape A (r+1) n).symm

/-- The block table for a tensor power repeats the same ordered list in each use. -/
def ProductTable.power {T : FiniteQuantumChannel} {C : Fin n → KrausChannel I O K}
    (t : ProductTable T C) (r : ℕ) :
    ProductTable (blockChannel T r) (fun j : Fin ((r+1)*n) => C (finProdFinEquiv.symm j).2) where
  i := expandBasis t.i r
  o := expandBasis t.o r
  k := expandBasis t.k r
  entries u a b := by
    change (positiveTensorPower T.channel r).kraus u a b = _
    erw [TensorFlags.tensor_kraus]
    simp_rw [t.entries]
    let f := fun j : Fin ((r+1)*n) => (C (finProdFinEquiv.symm j).2).kraus
      ((expandBasis t.k r) u j) ((expandBasis t.o r) a j) ((expandBasis t.i r) b j)
    change _ = ∏ j, f j
    rw [← finProdFinEquiv.prod_comp f, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro u₀ _
    apply Finset.prod_congr rfl
    intro j _
    let z := finProdFinEquiv (u₀,j)
    change _ = (C (finProdFinEquiv.symm z).2).kraus
      (t.k (TensorFlags.tuple _ r u (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
      (t.o (TensorFlags.tuple _ r a (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
      (t.i (TensorFlags.tuple _ r b (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
    rw [show finProdFinEquiv.symm z = (u₀,j) from finProdFinEquiv.symm_apply_apply _]

def tableRelabel {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {C : Fin n → KrausChannel I O K}
    {S T : FiniteQuantumChannel} (t : ProductTable S C) (s : ProductTable T C) : Relabel S T where
  i := t.i.trans s.i.symm
  o := t.o.trans s.o.symm
  k := t.k.trans s.k.symm
  entries u a b := by
    rw [t.entries, s.entries]
    simp

end Nonadditivity.DeterministicCatalogue
end
end


