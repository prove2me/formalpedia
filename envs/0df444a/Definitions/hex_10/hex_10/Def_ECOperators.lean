-- Prove2me | Definitions.hex_10.hex_10.Def_ECOperators
-- name    : ECOperators
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:16:40.742067+00:00
-- url     : https://prove2.me/theorems/1010004f-b6a7-52dd-824c-751cc5b5e161
-- title:
--   Pauli representations and subsystem ranks
-- statement:
--   For a nondegenerate alternating form over the binary field, the associated Pauli matrices form an orthogonal operator basis. Restriction to a subspace reduces bounds on squared coefficients to the rank of the form on that subspace and the dimension of its radical. The tensor version allows entangled inputs across channel uses.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.2 and A.4, pp. 13–14 and 17–18.

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_50.hex_2c.Def_ECGeometry
import Definitions.hex_c2.hex_7a.Def_ECBase03

-- EntanglementCost.Binary.Signs
/-!
# The binary phase convention

Division by two in the usual odd-characteristic Weyl law is unavailable.
Use an upper triangle of the alternating form on a complement to a
maximal isotropic subspace.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V]

def sign (x : K) : ℂ := if x = 0 then 1 else -1

theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_add (x y : K) : sign (x+y) = sign x * sign y := by
  have bit : ∀ a : K, a = 0 ∨ a = 1 := by decide
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;>
    simp [sign,show (1:K)+1=0 by decide]

theorem sign_unit (x : K) : Complex.normSq (sign x) = 1 := by
  unfold sign; split <;> simp

theorem sign_star (x : K) : star (sign x) = sign x := by
  unfold sign; split <;> simp

theorem sign_square (x : K) : sign x * sign x = 1 := by
  unfold sign; split <;> simp

theorem triangular [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (alt : B.IsAlt) :
    ∃ T : LinearMap.BilinForm K V, ∀ x y, T x y - T y x = B x y := by
  let e := finBasis K V
  let M : Matrix _ _ K := Matrix.of fun (i j : Fin (finrank K V)) =>
    if i < j then B (e i) (e j) else 0
  let T := Matrix.toBilin e M
  have entry (i j) : T (e i) (e j) = M i j := by
    unfold T
    rw [← LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_toBilin]
  have eq : T - T.flip = B := by
    apply (LinearMap.BilinForm.toMatrix e).injective
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
    change T (e i) (e j) - T (e j) (e i) = _
    rw [entry,entry]
    rcases lt_trichotomy i j with h|h|h
    · simp [M,h,h.not_gt]
    · subst j; simp [M,alt (e i)]
    · simp [M,h,h.not_gt,alt.neg_eq]
  exact ⟨T,fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y⟩

variable [Finite V]

theorem phase_space (B : LinearMap.BilinForm K V) (alt : B.IsAlt) (nd : B.Nondegenerate) :
    ∃ R : Submodule K V, finrank K R + finrank K R = finrank K V ∧
    ∃ (q : V →ₗ[K] R) (p : V →ₗ[K] Dual K R), ∀ x y, p x (q y) - p y (q x) = B x y := by
  obtain ⟨L,R,iso,comp,dim⟩ := Nonadditivity.PhysicalWeyl.lagrangian B alt nd
  let e := (Submodule.prodEquivOfIsCompl L R comp).symm
  let l := (LinearMap.fst K L R).comp e.toLinearMap
  let q := (LinearMap.snd K L R).comp e.toLinearMap
  have split (x : V) : (l x).val + (q x).val = x :=
    (Submodule.prodEquivOfIsCompl L R comp).apply_symm_apply x
  obtain ⟨T,ht⟩ := triangular (B.restrict R) (fun r => alt r.val)
  let p : V →ₗ[K] Dual K R := B.compl₁₂ (L.subtype.comp l) R.subtype + LinearMap.comp T q
  refine ⟨R,dim,q,p,fun x y => ?_⟩
  change B (l x).val (q y).val + T (q x) (q y) -
    (B (l y).val (q x).val + T (q y) (q x)) = _
  have zero : B (l x).val (l y).val = 0 := iso.le (l y).property _ (l x).property
  have hh : T (q x) (q y) - T (q y) (q x) = B (q x).val (q y).val := ht _ _
  conv => rhs; rw [← split x,← split y,map_add B,LinearMap.add_apply,map_add,map_add,zero,
    ← alt.neg_eq (l y).val (q x).val,← hh]
  abel

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Shifts
/-! Unitary signed permutations over a binary vector space. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [AddCommGroup d] [Module K d]
  [Fintype d] [DecidableEq d] (q : V →ₗ[K] d) (p : V →ₗ[K] Dual K d)

def shift (v : V) : Matrix d d ℂ := Matrix.of fun a b =>
  if a = q v+b then sign (p v b) else 0

omit [Fintype d] in
theorem shift_zero : shift q p 0 = 1 := by
  ext a b
  simp [shift,sign_zero,Matrix.one_apply]

theorem shift_mul (x y : V) :
    shift q p x * shift q p y = sign (p x (q y)) • shift q p (x+y) := by
  ext a b
  rw [Matrix.mul_apply,sum_eq_single (q y+b)]
  · simp only [shift,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,map_add,
      LinearMap.add_apply,add_assoc,sign_add,if_true]
    split <;> simp [mul_assoc]
  · intro j _ hj
    simp [shift,hj]
  · simp

theorem shift_unit (x : V) : shift q p x ∈ unitary (Matrix d d ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext a b
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_apply,sum_eq_single (q x+b)]
  · by_cases eq : a = b
    · subst a
      simp [shift,Matrix.conjTranspose_apply,sign_star,sign_square]
    · simp [shift,Matrix.conjTranspose_apply,eq,Ne.symm eq]
  · intro j _ hj
    simp [shift,hj]
  · simp

theorem shift_comm (B : LinearMap.BilinForm K V)
    (phase : ∀ x y, p x (q y) - p y (q x) = B x y) (x y : V) :
    shift q p y * shift q p x =
      if B x y = 0 then shift q p x * shift q p y else -(shift q p x * shift q p y) := by
  rw [shift_mul,shift_mul,add_comm y x,← phase x y]
  simp only [sub_eq_zero]
  by_cases e : p x (q y) = p y (q x)
  · simp [e]
  have h : sign (p y (q x)) = -sign (p x (q y)) := by
    have bit : ∀ a : K, a = 0 ∨ a = 1 := by decide
    rcases bit (p x (q y)) with a|a <;> rcases bit (p y (q x)) with b|b <;>
      simp [sign,a,b] at e ⊢
  rw [if_neg e,h,neg_smul]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Orthogonal
/-! Orthogonality follows from nondegeneracy of the commutation signs. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [AddCommGroup d] [Module K d]
  [Fintype d] [DecidableEq d] (q : V →ₗ[K] d) (p : V →ₗ[K] Dual K d)

theorem shift_traceless (B : LinearMap.BilinForm K V) (nd : B.Nondegenerate)
    (phase : ∀ x y, p x (q y) - p y (q x) = B x y) {x : V} (hx : x ≠ 0) :
    (shift q p x).trace = 0 := by
  have ex : ∃ y, B x y ≠ 0 := by
    by_contra! h
    exact hx (nd.1 x h)
  obtain ⟨y,hy⟩ := ex
  have comm := shift_comm q p B phase x y
  rw [if_neg hy] at comm
  let A := shift q p y
  let X := shift q p x
  have h : X.trace = -X.trace := by
    calc
      _ = (star A * (A * X)).trace := by rw [← Matrix.mul_assoc,(shift_unit q p y).1,Matrix.one_mul]
      _ = (star A * -(X*A)).trace := by rw [show A * X = -(X*A) from comm]
      _ = -X.trace := by
        rw [mul_neg,Matrix.trace_neg,Matrix.trace_mul_comm,Matrix.mul_assoc,
          (shift_unit q p y).2,Matrix.mul_one]
  exact (mul_eq_zero.mp (show 2 * X.trace = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left
    (by norm_num)

theorem shift_orth [DecidableEq V] (B : LinearMap.BilinForm K V) (nd : B.Nondegenerate)
    (phase : ∀ x y, p x (q y) - p y (q x) = B x y) (x y : V) :
    ((shift q p x)ᴴ * shift q p y).trace = if x = y then (Fintype.card d:ℂ) else 0 := by
  rw [← Matrix.star_eq_conjTranspose]
  by_cases e : x = y
  · rw [if_pos e,← e,(shift_unit q p x).1]
    simp
  have h : shift q p x * shift q p (y-x) = sign (p x (q (y-x))) • shift q p y := by
    rw [shift_mul,add_comm x (y-x),sub_add_cancel]
  have h' := congrArg (fun A => (star (shift q p x) * A).trace) h
  rw [← Matrix.mul_assoc,(shift_unit q p x).1,Matrix.one_mul,Matrix.mul_smul,Matrix.trace_smul,
    shift_traceless q p B nd phase (sub_ne_zero.mpr (Ne.symm e))] at h'
  rw [if_neg e]
  exact (smul_eq_zero.mp h'.symm).resolve_left (by unfold sign; split <;> simp)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Paulis
/-!
# A Pauli basis for every nonsingular binary alternating form

The representatives are real signed permutation matrices. They need
not be Hermitian. The doubled operators used for the moment bound are.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Matrix
variable {V : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  {d : Type} [Fintype d] [DecidableEq d]

structure Paulis (B : LinearMap.BilinForm K V) (d : Type) [Fintype d] [DecidableEq d] where
  W : V → Matrix d d ℂ
  unit : ∀ v, W v ∈ unitary (Matrix d d ℂ)
  zero : W 0 = 1
  mul : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y)
  comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y)
  card : Fintype.card V = Fintype.card d ^ 2
  orth : ∀ x y, ((W x)ᴴ * W y).trace = if x = y then (Fintype.card d:ℂ) else 0
  real : ∀ v i j, star (W v i j) = W v i j

open scoped Classical in
theorem exists_paulis (B : LinearMap.BilinForm K V) (alt : B.IsAlt) (nd : B.Nondegenerate) :
    ∃ R : Submodule K V, Nonempty (Paulis B R) := by
  obtain ⟨R,dim,q,p,phase⟩ := phase_space B alt nd
  refine ⟨R,⟨{ W := shift q p, unit := shift_unit q p, zero := shift_zero q p
               mul := fun x y => ⟨_,sign_unit _,shift_mul q p x y⟩
               comm := shift_comm q p B phase
               card := ?_
               orth := shift_orth q p B nd phase
               real := ?_ }⟩⟩
  · rw [Module.card_eq_pow_finrank (K:=K) (V:=V),Module.card_eq_pow_finrank (K:=K) (V:=R),
      ← dim,pow_add,sq]
  · intro v i j
    simp only [shift,Matrix.of_apply]
    split <;> simp [sign_star]

namespace Paulis
variable {B : LinearMap.BilinForm K V} (P : Paulis B d)

def displacement (nd : B.Nondegenerate) (f : Dual K V) : unitary (Matrix d d ℂ) :=
  ⟨P.W ((B.toDual nd).symm f),P.unit _⟩

theorem conjugate (nd : B.Nondegenerate) (f : Dual K V) (v : V) :
    (P.displacement nd f : Matrix d d ℂ)ᴴ * P.W v * (P.displacement nd f : Matrix d d ℂ) =
      sign (f v) • P.W v := by
  let x := (B.toDual nd).symm f
  have he : B x v = f v := LinearMap.BilinForm.apply_toDual_symm_apply f v
  change (P.W x)ᴴ * P.W v * P.W x = _
  rw [← Matrix.star_eq_conjTranspose,Matrix.mul_assoc,P.comm x v,he]
  by_cases h : f v = 0
  · rw [if_pos h,← Matrix.mul_assoc,(P.unit x).1,Matrix.one_mul,h,sign_zero,one_smul]
  · rw [if_neg h,mul_neg,← Matrix.mul_assoc,(P.unit x).1,Matrix.one_mul,sign,if_neg h,neg_one_smul]

end Paulis
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Eigen
/-!
# Common eigenvectors for the intertwining maps

Each map squares to a scalar. Adding a suitable multiple of the current
vector therefore produces an eigenvector without leaving the previously
chosen eigenspaces.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Matrix Classical

theorem common_vector {X I : Type} [AddCommGroup X] [Module ℂ X] [Nontrivial X]
    (F : I → X →ₗ[ℂ] X) (comm : ∀ i j x, F i (F j x) = F j (F i x))
    (square : ∀ i, ∃ a : ℂ, ∀ x, F i (F i x) = a • x) (s : Finset I) :
    ∃ x : X, x ≠ 0 ∧ ∀ i ∈ s, ∃ c : ℂ, F i x = c • x := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := exists_ne (0:X)
    exact ⟨x,hx,by simp⟩
  | insert i t _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨a,ha⟩ := square i
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
    by_cases zero : F i x + z • x = 0
    · refine ⟨x,hx,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|ht
      · exact ⟨-z,by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left zero⟩
      exact h j ht
    refine ⟨_,zero,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|ht
    · exact ⟨z,by rw [map_add,map_smul,ha,smul_add,smul_smul,← sq,hz,add_comm]⟩
    obtain ⟨c,hc⟩ := h j ht
    exact ⟨c,by rw [map_add,map_smul,comm j i,hc,map_smul,smul_add,smul_comm z]⟩

variable {V d e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  {B : LinearMap.BilinForm K V} (P : Paulis B d) (Q : Paulis B e)

noncomputable def conjugator (v : V) : Matrix d e ℂ →ₗ[ℂ] Matrix d e ℂ where
  toFun A := P.W v * A * (Q.W v)ᴴ
  map_add' A C := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by simp

theorem intertwiners_commute (u v : V) (A : Matrix d e ℂ) :
    conjugator P Q u (conjugator P Q v A) = conjugator P Q v (conjugator P Q u A) := by
  have eq (x y : V) : conjugator P Q x (conjugator P Q y A) =
      (P.W x * P.W y) * A * (Q.W x * Q.W y)ᴴ := by
    simp [conjugator,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [eq,eq,P.comm u v,Q.comm u v]
  split <;> simp

theorem intertwiners_square (u : V) :
    ∃ c : ℂ, ∀ A : Matrix d e ℂ, conjugator P Q u (conjugator P Q u A) = c • A := by
  have huu : u+u = 0 := by rw [← two_smul K,show (2:K) = 0 by decide,zero_smul]
  obtain ⟨a,_,ha⟩ := P.mul u u
  obtain ⟨b,_,hb⟩ := Q.mul u u
  refine ⟨a * star b, fun A => ?_⟩
  calc
    _ = (P.W u * P.W u) * A * (Q.W u * Q.W u)ᴴ := by
      simp [conjugator,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [ha,hb,huu,P.zero,Q.zero,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,mul_comm]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Commuting
/-!
# Fixing phases on a commuting family

Dividing each representative by its eigenvalue on a common eigenvector
removes the projective phase. This works also for the third axis, whose
real representatives may square to minus the identity.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical Matrix
variable {V d G : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [AddCommGroup G] [Module K G] [Fintype G]
  {B : LinearMap.BilinForm K V} (P : Paulis B d) (L : G →ₗ[K] V)

structure Lift where
  U : G → Matrix d d ℂ
  unit : ∀ x, U x ∈ unitary (Matrix d d ℂ)
  phase : ∀ x, ∃ c : ℂ, Complex.normSq c = 1 ∧ U x = c • P.W (L x)
  zero : U 0 = 1
  add : ∀ x y, U (x+y) = U x * U y

theorem elementary {W : Type} [AddCommGroup W] [Module K W] (x : W) : x+x = 0 := by
  rw [← two_smul K,show (2:K) = 0 by decide,zero_smul]

theorem lift_exists [Nonempty d] (iso : ∀ x y, B (L x) (L y) = 0) :
    Nonempty (Lift P L) := by
  let W (x : G) := P.W (L x)
  have law (x y : G) : ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y) := by
    unfold W
    rw [map_add]
    exact P.mul _ _
  have zero : W 0 = 1 := by simp only [W,map_zero,P.zero]
  let F (x : G) := Matrix.toLin' (W x)
  have comm (x y : G) (v : d → ℂ) : F x (F y v) = F y (F x v) := by
    change W x *ᵥ (W y *ᵥ v) = W y *ᵥ (W x *ᵥ v)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    unfold W
    rw [P.comm (L x) (L y),if_pos (iso x y)]
  have sq (x : G) : ∃ c : ℂ, ∀ v, F x (F x v) = c • v := by
    obtain ⟨c,_,h⟩ := law x x
    refine ⟨c,fun v => ?_⟩
    change W x *ᵥ (W x *ᵥ v) = _
    rw [Matrix.mulVec_mulVec,h,elementary,zero,Matrix.smul_mulVec,Matrix.one_mulVec]
  obtain ⟨v,hv,e⟩ := common_vector F comm sq univ
  choose a ha using fun x => e x (mem_univ x)
  have ev (x : G) : W x *ᵥ v = a x • v := ha x
  have cocycle (x y : G) (c : ℂ) (eq : W x * W y = c • W (x+y)) :
      a x * a y = c * a (x+y) := by
    have h := congrArg (fun M : Matrix d d ℂ => M *ᵥ v) eq
    change (W x * W y) *ᵥ v = (c • W (x+y)) *ᵥ v at h
    rw [← Matrix.mulVec_mulVec,ev,Matrix.mulVec_smul,ev,smul_smul,
      Matrix.smul_mulVec,ev,smul_smul,mul_comm (a y)] at h
    exact smul_left_injective ℂ hv h
  have az : a 0 = 1 := by
    apply smul_left_injective ℂ hv
    change a 0 • v = (1:ℂ) • v
    rw [← ev,zero,Matrix.one_mulVec,one_smul]
  have norm (x : G) : Complex.normSq (a x) = 1 := by
    obtain ⟨c,hc,h⟩ := law x x
    have e' := congrArg Complex.normSq (cocycle x x c h)
    rw [elementary,az,mul_one,hc,Complex.normSq_mul] at e'
    nlinarith only [e',Complex.normSq_nonneg (a x)]
  have nz (x : G) : a x ≠ 0 := fun hz => by simpa [hz] using norm x
  refine ⟨⟨fun x => (a x)⁻¹ • W x,?_,?_,?_,?_⟩⟩
  · intro x
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,← Matrix.star_eq_conjTranspose,show star (W x) * W x = 1 from (P.unit _).1,
      Complex.star_def,mul_comm _ (a x)⁻¹,Complex.mul_conj,Complex.normSq_inv,norm]
    simp
  · exact fun x => ⟨_,by rw [Complex.normSq_inv,norm,inv_one],rfl⟩
  · simp [az,zero]
  · intro x y
    obtain ⟨c,_,h⟩ := law x y
    rw [Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,smul_smul]
    apply congrArg (fun s : ℂ => s • W (x+y))
    field_simp [nz]
    first | exact cocycle x y c h | linear_combination cocycle x y c h

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Span
/-! A matrix commuting with the whole Pauli basis is scalar. -/
noncomputable section
namespace EntanglementCost.Binary.Paulis
open scoped Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

theorem independent : LinearIndependent ℂ P.W := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have h := congrArg (fun M : Matrix d d ℂ => ((P.W v)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,P.orth,Matrix.trace_zero,mul_ite,mul_zero] at h
  simpa using h

theorem spans : Submodule.span ℂ (Set.range P.W) = ⊤ := by
  apply P.independent.span_eq_top_of_card_eq_finrank
  simpa [Module.finrank_matrix,sq] using P.card

theorem scalar (X : Matrix d d ℂ) (comm : ∀ v, P.W v * X = X * P.W v) :
    ∃ c : ℂ, X = c • (1 : Matrix d d ℂ) := by
  have h : X ∈ Set.center (Matrix d d ℂ) := by
    rw [Semigroup.mem_center_iff]
    intro Y
    have hy : Y ∈ Submodule.span ℂ (Set.range P.W) := by rw [P.spans]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem Y h => obtain ⟨v,rfl⟩ := h; exact comm v
    | zero => simp
    | add _ _ _ _ ha hb => rw [Matrix.add_mul,Matrix.mul_add,ha,hb]
    | smul _ _ _ he => rw [Matrix.smul_mul,Matrix.mul_smul,he]
  rw [Matrix.center_eq_range] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  rw [← hc]
  ext i j
  by_cases e : i = j <;> simp [Matrix.scalar_apply,e]

end EntanglementCost.Binary.Paulis

end

-- EntanglementCost.Binary.Tensor
/-! Real Pauli bases on a symplectic summand and its complement. -/
noncomputable section
namespace EntanglementCost.Binary.Paulis
open Module Submodule
open scoped Classical Matrix Kronecker
variable {V d e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  {B : LinearMap.BilinForm K V}

theorem comm_sign (P : Paulis B d) (x y : V) :
    P.W y * P.W x = sign (B x y) • (P.W x * P.W y) := by
  rw [P.comm,sign]
  split <;> simp

def tensor (alt : B.IsAlt) (S : Submodule K V)
    (hc : IsCompl S (B.orthogonal S)) (P : Paulis (B.restrict S) d)
    (Q : Paulis (B.restrict (B.orthogonal S)) e) : Paulis B (d × e) := by
  let f := (S.prodEquivOfIsCompl (B.orthogonal S) hc).symm
  have parts (v : V) : (f v).1.val + (f v).2.val = v :=
    (S.prodEquivOfIsCompl (B.orthogonal S) hc).apply_symm_apply v
  have cross (s : S) (t : B.orthogonal S) : B s.val t.val = 0 := t.property s.val s.property
  have phase (v w : V) : B v w =
      B.restrict S (f v).1 (f w).1 + B.restrict (B.orthogonal S) (f v).2 (f w).2 := by
    calc
      _ = B ((f v).1.val+(f v).2.val) ((f w).1.val+(f w).2.val) := by rw [parts,parts]
      _ = _ := by simp [map_add,cross,alt.isRefl _ _ (cross (f w).1 (f v).2)]
  refine ⟨fun v => P.W (f v).1 ⊗ₖ Q.W (f v).2,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,
      (P.unit _).1,(Q.unit _).1,Matrix.one_kronecker_one]
  · simp [P.zero,Q.zero]
  · intro v w
    obtain ⟨x,hx,ex⟩ := P.mul (f v).1 (f w).1
    obtain ⟨y,hy,ey⟩ := Q.mul (f v).2 (f w).2
    refine ⟨x*y,by rw [map_mul,hx,hy,one_mul],?_⟩
    rw [← Matrix.mul_kronecker_mul,ex,ey,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
    simp only [map_add,Prod.fst_add,Prod.snd_add]
  · intro v w
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,P.comm_sign (f v).1,
      Q.comm_sign (f v).2,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,← sign_add,
      ← phase,sign]
    split <;> simp
  · rw [Fintype.card_congr f.toEquiv,Fintype.card_prod,Fintype.card_prod,P.card,Q.card,mul_pow]
  · intro v w
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
      P.orth,Q.orth,Fintype.card_prod,Nat.cast_mul]
    by_cases h : v = w
    · simp [h]
    · have ne : (f v).1 ≠ (f w).1 ∨ (f v).2 ≠ (f w).2 := by
        by_contra! he; exact h (f.injective (Prod.ext he.1 he.2))
      rcases ne with ne|ne <;> simp [ne,h]
  · intro v i j
    simp only [Matrix.kroneckerMap_apply,star_mul',P.real,Q.real]

theorem left (alt : B.IsAlt) (S : Submodule K V)
    (hc : IsCompl S (B.orthogonal S)) (P : Paulis (B.restrict S) d)
    (Q : Paulis (B.restrict (B.orthogonal S)) e) (s : S) :
    (tensor alt S hc P Q).W s.val = P.W s ⊗ₖ (1:Matrix e e ℂ) := by
  let f := S.prodEquivOfIsCompl (B.orthogonal S) hc
  have h : f (s,0) = s.val := by change s.val + (0:V) = _; rw [add_zero]
  change P.W (f.symm s.val).1 ⊗ₖ Q.W (f.symm s.val).2 = _
  rw [← h,LinearEquiv.symm_apply_apply,Q.zero]

end EntanglementCost.Binary.Paulis

end

-- EntanglementCost.Binary.Transport
/-! Realize a Pauli basis on a register of prescribed cardinality. -/
noncomputable section
namespace EntanglementCost.Binary
open Module
open scoped Classical Matrix
variable {V d e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  {B : LinearMap.BilinForm K V}

def Paulis.transport (P : Paulis B d) (f : d ≃ e) : Paulis B e := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ f
  have starE (X : Matrix d d ℂ) : star (E X) = E (star X) := rfl
  refine ⟨fun v => E (P.W v),?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [starE,← map_mul,(P.unit v).1,map_one]
  · simp [P.zero]
  · intro v w
    obtain ⟨z,hz,he⟩ := P.mul v w
    exact ⟨z,hz,by rw [← map_mul,he,map_smul]⟩
  · intro v w
    rw [← map_mul,← map_mul,P.comm]
    split <;> simp
  · rw [P.card,Fintype.card_congr f]
  · intro v w
    change (E (P.W v)ᴴ * E (P.W w)).trace = _
    rw [← map_mul,Matrix.trace_map,P.orth,Fintype.card_congr f]
  · intro v i j
    exact P.real v (f.symm i) (f.symm j)

theorem prescribed (B : LinearMap.BilinForm K V) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (d : Type) [Fintype d] [DecidableEq d] (size : Fintype.card V = Fintype.card d ^ 2) :
    Nonempty (Paulis B d) := by
  obtain ⟨R,⟨P⟩⟩ := exists_paulis B alt nd
  have eq := P.card.symm.trans size
  have he : Fintype.card R = Fintype.card d := by nlinarith
  exact ⟨P.transport (Fintype.equivOfCardEq he)⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Intertwiner
/-!
# Unitary equivalence up to phase

A common eigenmatrix for A ↦ P(v) A Q(v)† has Gram matrix commuting
with the whole second Pauli basis. Dividing by a single positive scalar
therefore gives the required isometry.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Matrix ComplexOrder ComplexConjugate
variable {V d e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]
  {B : LinearMap.BilinForm K V} (P : Paulis B d) (Q : Paulis B e)

omit [Nonempty d] [Nonempty e] in
private theorem gram_comm (A : Matrix d e ℂ) (ne : A ≠ 0)
    (v : V) (z : ℂ) (eig : conjugator P Q v A = z • A) :
    Q.W v * (Aᴴ*A) = (Aᴴ*A) * Q.W v := by
  let X := Aᴴ*A
  let Y := Q.W v
  have eq : Y * X * Yᴴ = (star z * z) • X := by
    have r := congrArg (fun T : Matrix d e ℂ => Tᴴ*T) eig
    change (P.W v * A * Yᴴ)ᴴ * (P.W v * A * Yᴴ) = (z • A)ᴴ * (z • A) at r
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at r
    rw [← show _ = (star z * z) • X from r]
    have h : (P.W v)ᴴ * P.W v = 1 := (P.unit v).1
    simp only [X,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P.W v)ᴴ,h,Matrix.one_mul]
  have mul : Yᴴ*Y = 1 := (Q.unit v).1
  have nz : X.trace ≠ 0 := fun h => ne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  have t := congrArg Matrix.trace eq
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,mul,Matrix.one_mul,
    Matrix.trace_smul,smul_eq_mul] at t
  have hz : star z * z = 1 := mul_right_cancel₀ nz (by rw [one_mul]; exact t.symm)
  rw [hz,one_smul] at eq
  change Y * X = X * Y
  calc
    _ = Y * X * (Yᴴ*Y) := by rw [mul,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,eq]

omit [DecidableEq d] [Nonempty d] in
private theorem normalize (A : Matrix d e ℂ) (ne : A ≠ 0) (z : ℂ)
    (eq : Aᴴ*A = z • (1:Matrix e e ℂ)) :
    ∃ c : ℂ, (c • A)ᴴ * (c • A) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty e›
  let x := ∑ j, Complex.normSq (A j i)
  have nz : z ≠ 0 := by
    intro h
    rw [h,zero_smul] at eq
    exact ne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [eq,Matrix.trace_zero]))
  have hx : (x:ℂ) = z := by
    have h := congrArg (fun M => M i i) eq
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_conj,mul_comm,x] using h
  have pos : 0 < x := lt_of_le_of_ne (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (fun h => nz (by rw [← hx,← h,Complex.ofReal_zero]))
  refine ⟨((Real.sqrt x:ℂ))⁻¹,?_⟩
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,eq,smul_smul,smul_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← hx,← mul_inv,
    ← Complex.ofReal_mul,Real.mul_self_sqrt pos.le,inv_mul_cancel₀ (by exact_mod_cast pos.ne'),one_smul]

theorem intertwiner :
    ∃ A : Matrix d e ℂ, Aᴴ * A = 1 ∧
      ∀ v, ∃ z : ℂ, P.W v * A = z • (A * Q.W v) := by
  obtain ⟨X,ne,eig⟩ := common_vector (conjugator P Q) (intertwiners_commute P Q)
    (intertwiners_square P Q) univ
  choose z h using fun v => eig v (mem_univ v)
  obtain ⟨r,hr⟩ := Q.scalar (Xᴴ * X) (fun v => gram_comm P Q X ne v (z v) (h v))
  obtain ⟨c,hc⟩ := normalize X ne r hr
  refine ⟨c • X,hc,fun v => ⟨z v,?_⟩⟩
  have hz : P.W v * X * (Q.W v)ᴴ = z v • X := h v
  have unit : (Q.W v)ᴴ * Q.W v = 1 := (Q.unit v).1
  have step := congrArg (fun M => M * Q.W v) hz
  rw [Matrix.mul_assoc,unit,Matrix.mul_one,Matrix.smul_mul] at step
  rw [Matrix.mul_smul,step,Matrix.smul_mul,smul_comm]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Observable
/-! The matrix entries of a Bell output are pulled-back matrix units. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical Matrix
variable {E d o : Type} [Fintype E] [Fintype d] [Fintype o] [DecidableEq o]

def observable (A : E → Matrix o d ℂ) (C : Matrix o o ℂ) :=
  ∑ e, (A e)ᴴ * C * A e

omit [Fintype d] in
private theorem matrix_unit (A : Matrix o d ℂ) (a b : o) (r s : d) :
    (Aᴴ * Matrix.single b a (1:ℂ) * A) s r = A a r * star (A b s) := by
  rw [Matrix.mul_apply,sum_eq_single a]
  · simp [Matrix.conjTranspose_apply,mul_comm]
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,zero_mul]
  · simp

theorem entry (A : E → Matrix o d ℂ) (X : Matrix d d ℂ) (a b : o) (r s : d) :
    (∑ e, (A e * X) a r * star ((A e * X) b s)) =
      (Xᴴ * observable A (Matrix.single b a (1:ℂ)) * X) s r := by
  have eq (e : E) : Xᴴ * ((A e)ᴴ * Matrix.single b a (1:ℂ) * A e) * X =
      (A e * X)ᴴ * Matrix.single b a (1:ℂ) * (A e * X) := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [observable,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,eq,matrix_unit]

variable {V : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [DecidableEq d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

def localSpan (T : Set V) := Submodule.span ℂ (P.W '' T)

theorem inverse_action (u v : V) :
    P.W u * P.W v * (P.W u)ᴴ = (P.W u)ᴴ * P.W v * P.W u := by
  rw [← Matrix.star_eq_conjTranspose,Matrix.mul_assoc _ (P.W v) (P.W u),P.comm u v]
  by_cases e : B u v = 0
  · have h := P.comm u v
    rw [if_pos e] at h
    rw [if_pos e,← Matrix.mul_assoc,(P.unit u).1,Matrix.one_mul,← h]
    rw [Matrix.mul_assoc,(P.unit u).2,Matrix.mul_one]
  · have h := P.comm u v
    rw [if_neg e] at h
    rw [if_neg e,mul_neg,← Matrix.mul_assoc,(P.unit u).1,Matrix.one_mul,
      show P.W u * P.W v = -(P.W v * P.W u) by rw [h,neg_neg],neg_mul,Matrix.mul_assoc,
      (P.unit u).2,Matrix.mul_one]

theorem same_observable (T : Set V) (u w t : V)
    (agree : ∀ v ∈ T, (P.W u)ᴴ * P.W v * P.W u = (P.W w)ᴴ * P.W v * P.W w)
    (C : Matrix d d ℂ) (hc : C ∈ localSpan P T) :
    (P.W t * (P.W u)ᴴ)ᴴ * C * (P.W t * (P.W u)ᴴ) =
      (P.W t * (P.W w)ᴴ)ᴴ * C * (P.W t * (P.W w)ᴴ) := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp only [Matrix.mul_add,Matrix.add_mul,hx,hy]
  | smul _ _ _ hx => simp only [Matrix.mul_smul,Matrix.smul_mul,hx]
  | mem C hc =>
    obtain ⟨v,hv,rfl⟩ := hc
    have eq := agree v hv
    rw [← inverse_action P,← inverse_action P] at eq
    have form (x : V) :
        (P.W t * (P.W x)ᴴ)ᴴ * P.W v * (P.W t * (P.W x)ᴴ) =
        P.W x * ((P.W t)ᴴ * P.W v * P.W t) * (P.W x)ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [form,form,Matrix.mul_assoc (P.W t)ᴴ,P.comm t v,← Matrix.star_eq_conjTranspose (P.W t)]
    split <;> simp only [mul_neg,neg_mul,← Matrix.mul_assoc,(P.unit t).1,Matrix.one_mul,eq]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Factor
/-! A tensor decomposition for each nondegenerate block of a fixed Pauli basis. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Submodule
open scoped Classical Matrix Kronecker
variable {V d e g : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype g] [DecidableEq g] [Nonempty g] {B : LinearMap.BilinForm K V}

omit [DecidableEq V] in
theorem complement (alt : B.IsAlt) (nd : B.Nondegenerate) (S : Submodule K V)
    (ns : (B.restrict S).Nondegenerate) :
    IsCompl S (B.orthogonal S) ∧ (B.restrict (B.orthogonal S)).Nondegenerate := by
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate alt.isRefl ns
  refine ⟨hc,?_⟩
  have a : (B.restrict (B.orthogonal S)).IsAlt := fun x => alt x.val
  apply a.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply Subtype.ext
  apply nd.1
  intro y
  obtain ⟨s,hs,t,ht,rfl⟩ : ∃ s ∈ S, ∃ t ∈ B.orthogonal S, s+t=y := by
    rw [← Submodule.mem_sup,hc.sup_eq_top]
    exact Submodule.mem_top
  exact (map_add (B x.val) _ _).trans (by rw [alt.isRefl s x.val (x.property s hs),zero_add]; exact hx ⟨t,ht⟩)

theorem factor (alt : B.IsAlt) (nd : B.Nondegenerate) (P : Paulis B d) (S : Submodule K V)
    (ns : (B.restrict S).Nondegenerate)
    (size : Fintype.card S = Fintype.card e ^ 2)
    (dim : Fintype.card d = Fintype.card e * Fintype.card g) :
    ∃ A : Matrix (e × g) d ℂ, Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧
      ∀ X : Matrix e e ℂ, Aᴴ * (X ⊗ₖ (1:Matrix g g ℂ)) * A ∈ localSpan P S := by
  obtain ⟨hc,nt⟩ := complement alt nd S ns
  have ht : Fintype.card (B.orthogonal S) = Fintype.card g ^ 2 := by
    have eq := Fintype.card_congr (S.prodEquivOfIsCompl (B.orthogonal S) hc).toEquiv
    rw [Fintype.card_prod,size,P.card,dim,mul_pow] at eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) eq
  obtain ⟨L⟩ := prescribed (B.restrict S) (fun x => alt x.val) ns e size
  obtain ⟨R⟩ := prescribed (B.restrict (B.orthogonal S)) (fun x => alt x.val) nt g ht
  let T := Paulis.tensor alt S hc L R
  obtain ⟨A,ha,he⟩ := intertwiner T P
  let iso : d ≃ e × g := Fintype.equivOfCardEq (by rw [dim,Fintype.card_prod])
  refine ⟨A,ha,(Matrix.mul_eq_one_comm_of_equiv iso).mp ha,?_⟩
  intro X
  have hX : X ∈ Submodule.span ℂ (Set.range L.W) := by rw [L.spans]; exact Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem X h =>
    obtain ⟨s,rfl⟩ := h
    obtain ⟨z,hz⟩ := he s.val
    rw [← Paulis.left alt S hc L R,Matrix.mul_assoc,hz,Matrix.mul_smul,
      ← Matrix.mul_assoc,ha,Matrix.one_mul]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨s.val,s.property,rfl⟩)
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  | smul r X _ hx =>
    rw [Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]
    exact Submodule.smul_mem _ r hx

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Embedding
/-! Kraus slices of a unitary followed by a flagged partial trace. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Matrix Kronecker Classical
variable {I d a e : Type} {O : I → Type} [Fintype I] [∀ i, Fintype (O i)]
  [DecidableEq I] [∀ i, DecidableEq (O i)] [Fintype d] [Fintype a]
  [Fintype e] [DecidableEq e]

def includeFlag (O : I → Type) (i : I) : Matrix (Σ j, O j) (O i) ℂ := by
  classical
  exact Matrix.of fun x y => if x = ⟨i,y⟩ then 1 else 0

theorem flag_iso (i : I) : (includeFlag O i)ᴴ * includeFlag O i = 1 := by
  ext x y
  rw [Matrix.mul_apply,sum_eq_single (Sigma.mk i y)]
  · by_cases eq : x = y
    · subst x; simp [includeFlag]
    · simp [includeFlag,eq,Ne.symm eq]
  · intro j _ hj; simp [includeFlag,hj]
  · simp

def sliceK (A : Matrix (a × e) d ℂ) (k : e) : Matrix a d ℂ :=
  A.submatrix (fun x => (x,k)) id

omit [Fintype d] in
theorem slice_observable (A : Matrix (a × e) d ℂ) (C : Matrix a a ℂ) :
    observable (sliceK A) C = Aᴴ * (C ⊗ₖ (1:Matrix e e ℂ)) * A := by
  ext x y
  simp only [observable,sliceK,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply]
  simp only [mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true]
  rw [sum_comm]


def flaggedSlice {o : Type*} (A : Matrix (a × e) d ℂ) (J : Matrix o a ℂ) (c : ℂ) (k : e) :=
  c • (J * sliceK A k)

omit [Fintype d] in
theorem pullback {o : Type} [Fintype o] (A : Matrix (a × e) d ℂ) (J : Matrix o a ℂ)
    (c : ℂ) (C : Matrix o o ℂ) :
    observable (flaggedSlice A J c) C =
      (star c * c) • (Aᴴ * ((Jᴴ * C * J) ⊗ₖ (1:Matrix e e ℂ)) * A) := by
  rw [← slice_observable]
  unfold observable
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [flaggedSlice,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
  rw [mul_comm c (star c)]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Word
/-! Products of Pauli systems over a finite set of sites. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {a e d : Type}

def wordMatrix (M : I → Matrix a e ℂ) : Matrix (I → a) (I → e) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

theorem word_mul [Fintype e] (M : I → Matrix a e ℂ) (N : I → Matrix e d ℂ) :
    wordMatrix M * wordMatrix N = wordMatrix (fun i => M i * N i) := by
  ext x y
  simp only [Matrix.mul_apply,wordMatrix,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => M i (x i) z * N i z (y i))).symm

omit [DecidableEq I] in
theorem word_adj (M : I → Matrix a e ℂ) :
    (wordMatrix M)ᴴ = wordMatrix (fun i => (M i)ᴴ) := by
  ext x y
  simp only [wordMatrix,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]

omit [DecidableEq I] in
theorem word_one [DecidableEq a] :
    wordMatrix (fun _ : I => (1:Matrix a a ℂ)) = 1 := by
  ext x y
  simp [wordMatrix,Matrix.one_apply,Fintype.prod_ite_zero,funext_iff]

omit [DecidableEq I] in
theorem word_smul (c : I → ℂ) (M : I → Matrix a e ℂ) :
    wordMatrix (fun i => c i • M i) = (∏ i, c i) • wordMatrix M := by
  ext x y
  simp only [wordMatrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]

theorem word_trace [Fintype a] (M : I → Matrix a a ℂ) :
    (wordMatrix M).trace = ∏ i, (M i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,wordMatrix,Matrix.of_apply]
  exact (Fintype.prod_sum (fun i z => M i z z)).symm

variable {V : Type} [AddCommGroup V] [Module K V]
  (B : LinearMap.BilinForm K V)

def wordForm (I : Type) [Fintype I] : LinearMap.BilinForm K (I → V) :=
  ∑ i, B.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

omit [DecidableEq I] in
theorem word_apply (x y : I → V) : wordForm B I x y = ∑ i, B (x i) (y i) := by
  simp only [wordForm,LinearMap.sum_apply,LinearMap.compl₁₂_apply,LinearMap.proj_apply]

omit [DecidableEq I] in
theorem word_alt (alt : B.IsAlt) : (wordForm B I).IsAlt := by
  intro x
  rw [word_apply,sum_eq_zero (fun i _ => alt (x i))]

theorem word_at (x : I → V) (i : I) (v : V) :
    wordForm B I x (Pi.single i v) = B (x i) v := by
  rw [word_apply,sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem word_nd (alt : B.IsAlt) (nd : B.Nondegenerate) : (wordForm B I).Nondegenerate := by
  apply (word_alt B alt).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  funext i
  exact nd.1 _ fun y => (word_at B x i y).symm.trans (hx _)

omit [Fintype I] in
private theorem sign_sum (f : I → K) (s : Finset I) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert i s h ih => rw [sum_insert h,prod_insert h,sign_add,ih]

variable [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d] {B}

def Paulis.word (P : Paulis B d) (I : Type) [Fintype I] [DecidableEq I] : Paulis (wordForm B I) (I → d) where
  W x := wordMatrix (fun i => P.W (x i))
  unit x := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,word_adj,word_mul]
    simp only [← Matrix.star_eq_conjTranspose,fun v => (P.unit v).1,word_one]
  zero := by simp only [Pi.zero_apply,P.zero,word_one]
  mul x y := by
    choose c nc h using fun i => P.mul (x i) (y i)
    refine ⟨∏ i, c i,by rw [map_prod]; simp [nc],?_⟩
    rw [word_mul]
    simp only [h,Pi.add_apply,word_smul]
  comm x y := by
    have h (i) : P.W (y i) * P.W (x i) =
        sign (B (x i) (y i)) • (P.W (x i) * P.W (y i)) := by
      rw [P.comm (x i) (y i)]
      unfold sign
      split <;> simp
    rw [word_mul,word_mul,word_apply]
    simp only [h,word_smul,← sign_sum]
    unfold sign
    split <;> simp
  card := by rw [Fintype.card_fun,Fintype.card_fun,P.card,← pow_mul,← pow_mul,mul_comm]
  orth x y := by
    rw [word_adj,word_mul,word_trace]
    simp [P.orth,Fintype.prod_ite_zero,funext_iff]
  real x j k := by simp only [wordMatrix,Matrix.of_apply,star_prod,P.real]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Radical
/-!
# A two-copy proof of the Pauli coefficient estimate

On two copies the projective phases cancel, leaving only the
commutation sign. Squaring the sum of the doubled operators kills all
labels outside the radical. This avoids choosing a symplectic basis.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical Matrix.Norms.L2Operator Matrix Kronecker
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

variable (B : LinearMap.BilinForm K V) (A : V → Matrix d d ℂ)

omit [Fintype d] [DecidableEq d] in
private theorem sign_cancel (z : V) (hz : ¬∀ x, B x z = 0) :
    (∑ x, if B x z = 0 then A z else -A z) = 0 := by
  push Not at hz
  obtain ⟨v,hv⟩ := hz
  have flip (a c : K) (hc : c ≠ 0) : a+c = 0 ↔ a ≠ 0 := by
    revert a c; decide
  let f (x : V) := if B x z = 0 then A z else -A z
  have shift (x : V) : f (x+v) = -f x := by
    simp only [f,map_add,LinearMap.add_apply,flip _ _ hv]
    by_cases h : B x z = 0 <;> simp [h]
  have h := Equiv.sum_comp (Equiv.addRight v) f
  simp only [Equiv.coe_addRight,shift,sum_neg_distrib] at h
  have hh : (2:ℂ) • (∑ x, f x) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem radical_square (alt : B.IsAlt)
    (mul : ∀ x y, A x * A y = if B x y = 0 then A (x+y) else -A (x+y)) :
    (∑ x, A x) * (∑ x, A x) =
    ∑ z ∈ univ.filter (fun z => ∀ x, B x z = 0), (Fintype.card V) • A z := by
  have each (x : V) : ∑ y, A x * A y =
      ∑ z, if B x z = 0 then A z else -A z := by
    rw [← Equiv.sum_comp (Equiv.addLeft x)
      (fun z => if B x z = 0 then A z else -A z)]
    simp only [Equiv.coe_addLeft,map_add,alt x,zero_add,mul]
  rw [sum_mul]
  simp_rw [mul_sum,each]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hz : ∀ x, B x z = 0
  · simp [hz]
  · rw [if_neg hz]
    exact sign_cancel B A z hz

theorem radical_norm [Nonempty d] (alt : B.IsAlt)
    (unit : ∀ x, A x ∈ unitary Mat) (herm : ∀ x, (A x).IsHermitian)
    (mul : ∀ x y, A x * A y = if B x y = 0 then A (x+y) else -A (x+y)) :
    ‖∑ x, A x‖ ≤ Real.sqrt ((Fintype.card V:ℝ) *
      (univ.filter (fun z => ∀ x, B x z = 0)).card) := by
  have h : star (∑ x, A x) = ∑ x, A x := by
    rw [star_sum]
    exact sum_congr rfl fun x _ => (herm x).eq
  apply Real.le_sqrt_of_sq_le
  rw [sq,← CStarRing.norm_star_mul_self,h,radical_square B A alt mul]
  refine (norm_sum_le _ _).trans ?_
  have e (x : V) : ‖(Fintype.card V) • A x‖ = (Fintype.card V:ℝ) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
      CStarRing.norm_of_mem_unitary (unit x),mul_one]
  simp_rw [e]
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.PauliMass
/-!
# Squared expectations on a binary Pauli subspace

The phases of representatives can be arbitrary. No hypothesis about
the rank, purity or tensor structure of the input state is used.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset Nonadditivity
open scoped Classical Matrix.Norms.L2Operator Matrix Kronecker ComplexConjugate ComplexOrder
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

def doubled (A : Matrix d d ℂ) := A ⊗ₖ Aᴴ

theorem doubled_unitary (A : Mat) (u : A ∈ unitary Mat) :
    doubled A ∈ unitary (Matrix (d×d) (d×d) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change star A * A = 1 ∧ A * star A = 1 at u
  unfold doubled
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose,← Matrix.mul_kronecker_mul]
  change ((star A * A) ⊗ₖ (A * star A)) = _
  rw [u.1,u.2,Matrix.one_kronecker_one]

omit [Fintype d] [DecidableEq d] in
theorem cancel_phase (A : Mat) (c : ℂ) (hc : Complex.normSq c = 1) :
    doubled (c • A) = doubled A := by
  unfold doubled
  rw [Matrix.conjTranspose_smul,Matrix.smul_kronecker,Matrix.kronecker_smul,
      smul_smul,Complex.star_def,Complex.mul_conj,hc,Complex.ofReal_one,one_smul]

omit [Fintype V] [DecidableEq d] in
theorem doubled_product (B : LinearMap.BilinForm K V) (W : V → Mat)
    (law : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y))
    (comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y))
    (x y : V) :
    doubled (W x) * doubled (W y) =
      if B x y = 0 then doubled (W (x+y)) else -doubled (W (x+y)) := by
  obtain ⟨c,hc,e⟩ := law x y
  unfold doubled
  rw [← Matrix.mul_kronecker_mul,← Matrix.conjTranspose_mul,comm x y]
  split
  · rw [e]
    exact cancel_phase _ _ hc
  · rw [Matrix.conjTranspose_neg,← neg_one_smul ℂ (W x * W y)ᴴ,
      Matrix.kronecker_smul,neg_one_smul,e]
    exact congrArg Neg.neg (cancel_phase _ _ hc)

omit [Fintype V] in
theorem doubled_hermitian (B : LinearMap.BilinForm K V) (alt : B.IsAlt)
    (W : V → Mat) (unit : ∀ x, W x ∈ unitary Mat) (w0 : W 0 = 1)
    (law : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y))
    (comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y))
    (x : V) : (doubled (W x)).IsHermitian := by
  have e : x+x = 0 := by
    rw [← two_smul K, show (2:K) = 0 by decide,zero_smul]
  have hh := doubled_product B W law comm x x
  rw [if_pos (alt x),e,w0,show doubled (1:Mat) = 1 by
    rw [doubled,Matrix.conjTranspose_one,Matrix.one_kronecker_one]] at hh
  change star (doubled (W x)) = doubled (W x)
  exact left_inv_eq_right_inv (doubled_unitary _ (unit x)).1 hh

theorem pauli_mass [Nonempty d] (B : LinearMap.BilinForm K V) (alt : B.IsAlt)
    (W : V → Mat) (unit : ∀ x, W x ∈ unitary Mat) (w0 : W 0 = 1)
    (law : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y))
    (comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y))
    (ρ : Entropy.DensityMatrix d) :
    (∑ x, Complex.normSq (ρ.matrix * W x).trace) ≤
      Real.sqrt ((Fintype.card V:ℝ) * (univ.filter (fun z => ∀ x, B x z = 0)).card) := by
  have h := doubled_hermitian B alt W unit w0 law comm
  have eq := Moment.twoCopy_identity (fun _ => 1) W ρ.matrix ρ.positive.isHermitian
  simp only [one_mul,Complex.ofReal_one,one_smul] at eq
  rw [eq]
  refine le_trans ?_ (radical_norm B (fun x => doubled (W x)) alt
    (fun x => doubled_unitary _ (unit x)) h (doubled_product B W law comm))
  apply AdjointPurity.state_expectation_re_le_opNorm (ρ.tensor ρ)
  change star (∑ x, doubled (W x)) = _
  rw [star_sum]
  exact sum_congr rfl fun x _ => (h x).eq

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Restriction
/-! Restrict a doubled Pauli sum to an arbitrary binary subspace. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical Matrix.Norms.L2Operator Matrix Kronecker
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype d] [DecidableEq d] [Nonempty d]

def restricted (S : Submodule K V) (W : V → Matrix d d ℂ) :=
  ∑ x, Complex.ofReal (if x ∈ S then 1 else 0) • doubled (W x)

theorem restricted_bound (B : LinearMap.BilinForm K V) (alt : B.IsAlt)
    (W : V → Matrix d d ℂ) (unit : ∀ x, W x ∈ unitary (Matrix d d ℂ)) (w0 : W 0 = 1)
    (law : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y))
    (comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y))
    (S : Submodule K V) :
    (restricted S W).IsHermitian ∧
      ‖restricted S W‖ ≤ Real.sqrt ((Nat.card S:ℝ) * radCard B S) := by
  have eq : restricted S W = ∑ x : S, doubled (W x.val) := by
    unfold restricted
    simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
      ite_smul,one_smul,zero_smul,← sum_filter]
    exact sum_subtype _ (fun x => by simp) (fun x => doubled (W x))
  rw [eq]
  have herm := doubled_hermitian B alt W unit w0 law comm
  constructor
  · change star (∑ x : S, doubled (W x.val)) = _
    rw [star_sum]
    exact sum_congr rfl fun x _ => (herm _).eq
  · have bound := radical_norm (B.restrict S) (fun x : S => doubled (W x.val))
      (fun x => alt x.val) (fun x => doubled_unitary _ (unit _)) (fun x => herm _)
      (fun x y => doubled_product B W law comm x.val y.val)
    unfold radCard
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype (fun z : S => ∀ x : S, B x.val z.val = 0)]
    exact bound

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Weighted
/-!
# The weighted Pauli estimate for all tensor powers

The same subspace can occur at many sites. The proof uses the local norm
bound on each doubled operator before taking its expectation on the two
copies of the joint input.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset Nonadditivity
open scoped Classical Matrix.Norms.L2Operator Matrix Kronecker
variable {V d I : Type} [AddCommGroup V] [Module K V] [Fintype V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
theorem weighted_paulis (B : LinearMap.BilinForm K V) (alt : B.IsAlt)
    (W : V → Matrix d d ℂ) (unit : ∀ x, W x ∈ unitary (Matrix d d ℂ)) (w0 : W 0 = 1)
    (law : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y))
    (comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y))
    (support : V → Finset I) (S : Finset I → Submodule K V)
    (mem : ∀ t v, v ∈ S t ↔ support v ⊆ t)
    (bits : I → ℕ) (nullity : Finset I → ℕ)
    (size : ∀ t, Nat.card (S t) = (∏ i ∈ t, 2^bits i)^2)
    (rad : ∀ t, radCard B (S t) = 2^nullity t)
    (n : ℕ) (ρ : Entropy.DensityMatrix (Fin n → d)) :
    (∑ v : Fin n → V, (∏ j, ∏ i ∈ support (v j), ((2:ℝ)^(bits i+3))⁻¹) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W (v j))).trace) ≤
    (∑ t : Finset I, ((8:ℝ)^t.card)⁻¹ * Real.sqrt (2^nullity t))^n := by
  let m (v : Fin n → V) := Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W (v j))).trace
  refine weighted_supports n (fun v j => support (v j)) m (fun _ => Complex.normSq_nonneg _)
    bits nullity ?_
  intro t
  let w (j : Fin n) (x : V) : ℝ := if x ∈ S (t j) then 1 else 0
  have h (j : Fin n) := restricted_bound B alt W unit w0 law comm (S (t j))
  have bound := DeterministicEntropy.heterogeneous_moment w (fun _ => W) (fun j => (h j).1) ρ
  refine le_trans (le_trans ?_ bound) ?_
  · apply sum_le_sum
    intro v _
    by_cases hv : ∀ j, support (v j) ⊆ t j
    · have hw (j : Fin n) : w j (v j) = 1 := if_pos ((mem _ _).mpr (hv j))
      simp only [if_pos hv,hw,prod_const_one,one_mul,m,le_refl]
    · rw [if_neg hv]
      exact mul_nonneg (prod_nonneg fun i _ => by unfold w; split <;> norm_num)
        (Complex.normSq_nonneg _)
  · refine prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (h j).2.trans ?_
    rw [size,rad,Nat.cast_pow,Nat.cast_prod,Nat.cast_pow]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end EntanglementCost.Binary

end


