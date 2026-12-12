-- Prove2me | Definitions.hex_50.hex_2c.Def_ECGeometry
-- name    : ECGeometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:07.933186+00:00
-- url     : https://prove2.me/theorems/502c309a-337f-5173-9f1c-96e6f31cce3f
-- title:
--   Binary subspaces and linear hashes
-- statement:
--   For even $b\ge6$, the eight choices of a retained subsystem determine subspaces in a binary space of dimension $10b$. Counting intersections and averaging over changes of coordinates yields the required rank condition and a choice of symplectic coordinates with small weighted sum. Finite fields supply the linear hashes on the blocks.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.1, A.4 and A.5, pp. 13, 17–19.

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic

-- EntanglementCost.Binary.Frames
/-!
# Ordered independent tuples for Appendix A.1

Counting tuples rather than subspaces lets us use the same finite set
for both the upper bound and the multiplicity of each obstruction.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
abbrev K := ZMod 2
abbrev Space (b : ℕ) := Fin b → K
abbrev Frame (V : Type) [AddCommGroup V] [Module K V] (d : ℕ) :=
  {x : Fin d → V // LinearIndependent K x}

variable {d b : ℕ}
section General
variable {V : Type} [AddCommGroup V] [Module K V] [Finite V]

theorem transitive (x y : Frame V d) :
    ∃ g : V ≃ₗ[K] V, ∀ i, g (x.val i) = y.val i := by
  let f := x.property.linearCombinationEquiv.symm.trans y.property.linearCombinationEquiv
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,fun i => ?_⟩
  have e := hg (x.property.linearCombinationEquiv (Finsupp.single i 1))
  simpa [f] using e.symm

theorem frame_count (hd : d ≤ finrank K V) :
    Nat.card (Frame V d) = ∏ i : Fin d, (2 ^ finrank K V - 2 ^ i.val) := by
  simpa only [ZMod.card,K] using (card_linearIndependent (K:=ZMod 2) (V:=V) hd)

theorem bases_lower (h : finrank K V = d) :
    2 ^ (d*(d-1)) ≤ Nat.card (Frame V d) := by
  rw [frame_count h.ge,h]
  calc
    _ = ∏ _ : Fin d, (2:ℕ)^(d-1) := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm]
    _ ≤ _ := by
      apply prod_le_prod'
      intro i _
      have hi := Nat.pow_le_pow_right (by decide : 0<2) (show i.val ≤ d-1 by omega)
      have hd : d = d-1+1 := Nat.sub_add_cancel (by have := i.isLt; omega) |>.symm
      have he : (2:ℕ)^d = 2^(d-1)*2 := by
        conv => lhs; arg 2; rw [hd]
        rw [pow_succ]
      omega

theorem frame_fraction (U : Submodule K V) (h : finrank K U + d = finrank K V)
    (small : d ≤ finrank K U) :
    Nat.card (Frame U d) * 2^(d*d) ≤ Nat.card (Frame V d) := by
  rw [frame_count small,frame_count (show d ≤ finrank K V by omega)]
  have pow : (2:ℕ)^(d*d) = ∏ _ : Fin d, (2:ℕ)^d := by
    rw [prod_const,card_univ,Fintype.card_fin,pow_mul]
  rw [pow,← prod_mul_distrib]
  apply prod_le_prod'
  intro i _
  rw [Nat.sub_mul,← pow_add,h]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ (by positivity)) _

end General

theorem space_dim (b : ℕ) : finrank K (Space b) = b := by simp [Space]

theorem frames_lt (h : 0 < d) :
    Nat.card (Frame (Space b) d) < 2^(b*d) := by
  let z : Fin d → Space b := fun _ => 0
  have hz : ¬ LinearIndependent K z := fun hl => hl.ne_zero ⟨0,h⟩ rfl
  have hs : ({s : Fin d → Space b | LinearIndependent K s} : Set _) ⊂ Set.univ :=
    Set.ssubset_univ_iff.mpr (fun e => hz (show z ∈ {s | LinearIndependent K s} by rw [e]; trivial))
  have ht := Set.ncard_lt_ncard hs (Set.finite_univ)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at ht
  change Nat.card (Frame (Space b) d) < _ at ht
  simpa only [Space,K,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_mul] using ht

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.OrbitCount
/-! Count automorphisms that send a fixed frame into a prescribed subspace. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module K V] [Finite V]

abbrev Auto (V : Type) [AddCommGroup V] [Module K V] := V ≃ₗ[K] V

theorem autoFinite : Finite (V ≃ₗ[K] V) :=
  Finite.of_injective (fun g : V ≃ₗ[K] V => (g : V → V)) (fun _ _ e => LinearEquiv.ext (congrFun e))

attribute [local instance] autoFinite

def inside (U : Submodule K V) (x : Frame V d) : Prop := ∀ i, x.val i ∈ U

def includeFrame (U : Submodule K V) (x : Frame U d) : Frame V d :=
  ⟨U.subtype ∘ x.val, x.property.map' _ (LinearMap.ker_eq_bot.mpr U.subtype_injective)⟩

omit [Finite V] in
theorem include_injective (U : Submodule K V) : Function.Injective (includeFrame (d:=d) U) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact Subtype.ext (congrFun (congrArg Subtype.val h) i)

def subframes (U : Submodule K V) : Frame U d ≃ {x : Frame V d // inside U x} where
  toFun x := ⟨includeFrame U x, fun i => (x.val i).property⟩
  invFun x := ⟨fun i => ⟨x.val.val i,x.property i⟩,
    LinearIndependent.of_comp U.subtype x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def transport (g : Auto V) : Frame V d ≃ Frame V d where
  toFun x := ⟨g ∘ x.val, x.property.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩
  invFun x := ⟨g.symm ∘ x.val, x.property.map' g.symm.toLinearMap (LinearMap.ker_eq_bot.mpr g.symm.injective)⟩
  left_inv x := by apply Subtype.ext; funext i; exact g.symm_apply_apply _
  right_inv x := by apply Subtype.ext; funext i; exact g.apply_symm_apply _

def hits (U : Submodule K V) (x : Frame V d) (g : Auto V) : Prop := ∀ i, g (x.val i) ∈ U

theorem count_hits (U : Submodule K V) (x : Frame V d) :
    Nat.card (Frame V d) * (∑ g : Auto V, if hits U x g then 1 else 0) =
      Nat.card (Auto V) * Nat.card (Frame U d) := by
  have same (y : Frame V d) : (∑ g : Auto V, if hits U y g then 1 else 0) =
      ∑ g : Auto V, if hits U x g then (1:ℕ) else 0 := by
    obtain ⟨a,ha⟩ := transitive x y
    have eq (g : Auto V) : hits U y g ↔ hits U x (g*a) := by
      simp only [hits,LinearEquiv.mul_apply,ha]
    simp_rw [eq]
    exact Equiv.sum_comp (Equiv.mulRight a) (fun g => if hits U x g then 1 else 0)
  have fixed (g : Auto V) : (∑ y : Frame V d, if hits U y g then 1 else 0) =
      Nat.card (Frame U d) := by
    change (∑ y, if inside U (transport g y) then 1 else 0) = _
    rw [Equiv.sum_comp (transport g) (fun y => if inside U y then (1:ℕ) else 0)]
    rw [sum_boole,Nat.cast_id,← Fintype.card_subtype,Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (subframes U)).symm
  have h := Finset.sum_comm (s:=univ) (t:=univ)
    (f:= fun (y : Frame V d) (g : Auto V) => if hits U y g then (1:ℕ) else 0)
  simp only [same,fixed,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at h
  exact h

theorem hits_bound (U : Submodule K V) (x : Frame V d)
    (h : finrank K U + d = finrank K V) (small : d ≤ finrank K U) :
    (∑ g : Auto V, if hits U x g then 1 else 0) * 2^(d*d) ≤ Nat.card (Auto V) := by
  have hpos : 0 < Nat.card (Frame V d) := Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,count_hits,mul_assoc,mul_comm (Nat.card (Frame V d))]
  exact Nat.mul_le_mul_left _ (frame_fraction U h small)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Avoidance
/-!
# Avoidance of simultaneous inclusions

The proof works for any order-reversing assignment of a subspace of
codimension d to each d-dimensional subspace.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite autoFinite
variable {b d : ℕ}

abbrev Sub (b : ℕ) := Submodule K (Space b)

def frameSpan (x : Frame (Space b) d) := Submodule.span K (Set.range x.val)

theorem span_dim (x : Frame (Space b) d) : finrank K (frameSpan x) = d := by
  rw [frameSpan,finrank_span_eq_card x.property,Fintype.card_fin]

theorem small_subspace (U : Sub b) (h : d ≤ finrank K U) :
    ∃ W : Sub b, W ≤ U ∧ finrank K W = d := by
  let y := finBasis K U
  let x : Frame U d := ⟨y ∘ Fin.castLE h, y.linearIndependent.comp _ (Fin.castLE_injective h)⟩
  refine ⟨frameSpan (includeFrame U x),Submodule.span_le.mpr ?_,span_dim _⟩
  rintro _ ⟨i,rfl⟩
  exact (x.val i).property

def embeds (T : Sub b → Sub b) (W : Sub b) (g : Auto (Space b)) : Prop :=
  ∀ v ∈ W, g v ∈ T W

variable (T : Sub b → Sub b)

private def mark (x : Frame (Space b) d) (g : Auto (Space b) × Auto (Space b)) : ℕ :=
  if hits (T (frameSpan x)) x g.1 ∧ hits (T (frameSpan x)) x g.2 then 1 else 0

private theorem per_frame (codim : ∀ W : Sub b, finrank K (T W) = b - finrank K W)
    (small : 2*d ≤ b) (x : Frame (Space b) d) :
    (∑ g, mark T x g) * (2^(d*d) * 2^(d*d)) ≤ Nat.card (Auto (Space b) × Auto (Space b)) := by
  let U := T (frameSpan x)
  have he : finrank K U = b-d := by unfold U; rw [codim,span_dim]
  have h := hits_bound U x (by rw [he,space_dim]; omega) (by omega)
  let f (g : Auto (Space b)) := if hits U x g then (1:ℕ) else 0
  have hmark (g j : Auto (Space b)) : mark T x (g,j) = f g * f j := by
    change (if hits U x g ∧ hits U x j then 1 else 0) = _
    unfold f
    by_cases h : hits U x g <;> simp [h]
  rw [Fintype.sum_prod_type,Nat.card_prod]
  simp only [hmark,← mul_sum,← sum_mul]
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul h h

private theorem per_pair (anti : Antitone T) (g : Auto (Space b) × Auto (Space b))
    (W : Sub b) (hW : finrank K W = d) (ha : embeds T W g.1) (hb : embeds T W g.2) :
    2^(d*(d-1)) ≤ ∑ x : Frame (Space b) d, mark T x g := by
  let ok (x : Frame (Space b) d) := hits (T (frameSpan x)) x g.1 ∧ hits (T (frameSpan x)) x g.2
  have adm (x : Frame W d) : ok (includeFrame W x) := by
    have inc : frameSpan (includeFrame W x) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact (x.val i).property
    exact ⟨fun i => anti inc (ha _ (x.val i).property),fun i => anti inc (hb _ (x.val i).property)⟩
  refine (bases_lower hW).trans ?_
  change Nat.card (Frame W d) ≤ ∑ x, if ok x then 1 else 0
  rw [sum_boole,Nat.cast_id,← Fintype.card_subtype,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun x => (⟨_,adm x⟩ : {x // ok x}))
    (fun x y e => include_injective W (congrArg Subtype.val e))

theorem avoid (anti : Antitone T) (codim : ∀ W : Sub b, finrank K (T W) = b - finrank K W)
    (pos : 0 < d) (small : 2*d ≤ b) (large : b+1 ≤ 3*d) :
    ∃ g h : Auto (Space b), ∀ W : Sub b, finrank K W = d →
      ¬ (embeds T W g ∧ embeds T W h) := by
  by_contra! fail
  let P := Auto (Space b) × Auto (Space b)
  let X := Frame (Space b) d
  have lo (g : P) : 2^(d*(d-1)) ≤ ∑ x : X, mark T x g := by
    obtain ⟨W,hW,ha,hb⟩ := fail g.1 g.2
    exact per_pair T anti g W hW ha hb
  have hL := sum_le_sum (s:=univ) (fun g _ => lo g)
  have hR := sum_le_sum (s:=univ) (fun x _ => per_frame T codim small x)
  rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,sum_comm] at hL
  rw [← sum_mul,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at hR
  have h := (Nat.mul_le_mul_right _ hL).trans hR
  rw [mul_assoc,mul_comm _ (Nat.card (Auto (Space b) × Auto (Space b)))] at h
  have h' := Nat.le_of_mul_le_mul_left h (Nat.card_pos_iff.mpr ⟨⟨(LinearEquiv.refl K _,LinearEquiv.refl K _)⟩,inferInstance⟩)
  have exp : b*d ≤ d*(d-1)+(d*d+d*d) := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have hl := Nat.mul_le_mul_right d large
    rw [add_mul,one_mul,mul_assoc] at hl
    omega
  rw [← pow_add,← pow_add] at h'
  exact (frames_lt (b:=b) pos).not_ge ((Nat.pow_le_pow_right (by decide) exp).trans h')

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Pairing
/-!
# The rank condition in Appendix A.1

The two equivalences below are the transposes of the maps used in the
displacements. The argument works for any nondegenerate reflexive pairing.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module LinearMap.BilinForm
variable {b : ℕ}

theorem small_intersections (hb : 6 ≤ b) (T : Sub b → Sub b)
    (anti : Antitone T) (codim : ∀ W : Sub b, finrank K (T W) = b - finrank K W) :
    ∃ A C : Auto (Space b), ∀ U : Sub b,
      finrank K ((U ⊓ (T U).map A.toLinearMap) ⊓ (U ⊓ (T U).map C.toLinearMap) : Sub b) ≤ b/3 := by
  let d := b/3+1
  obtain ⟨g,h,good⟩ := avoid (d:=d) T anti codim (Nat.succ_pos _)
    (by unfold d; omega) (by unfold d; omega)
  refine ⟨g.symm,h.symm,?_⟩
  intro U
  by_contra! large
  obtain ⟨W,inc,dim⟩ := small_subspace _ (show d ≤ _ from large)
  have sub : W ≤ U := le_trans inc (le_trans inf_le_left inf_le_left)
  apply good W dim
  constructor
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := (inc hv).1.2
    exact anti sub (by simpa using hu : g (g.symm u) ∈ T U)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := (inc hv).2.2
    exact anti sub (by simpa using hu : h (h.symm u) ∈ T U)

/-- By rank-nullity the restricted rank is dim Y minus dim (Xᗮ ∩ Y).
Multiplication by 18 clears all denominators in the paper's inequality. -/
theorem pairing (hb : 6 ≤ b) (B : LinearMap.BilinForm K (Space b))
    (nd : B.Nondegenerate) (refl : B.IsRefl) :
    ∃ A C : Auto (Space b), ∀ U : Sub b,
      let X := B.orthogonal U
      let Y := X.map A.toLinearMap
      let Z := X.map C.toLinearMap
      let r := fun D E : Sub b => finrank K E - finrank K (B.orthogonal D ⊓ E : Sub b)
      10*b ≤ 18*finrank K U + 6*(r X Y + r X Z + r Y Z) := by
  have dim (W : Sub b) : finrank K (B.orthogonal W) = b - finrank K W := by
    rw [finrank_orthogonal nd,space_dim]
  have anti : Antitone B.orthogonal := fun _ _ h => orthogonal_le h
  obtain ⟨A,C,h⟩ := small_intersections hb B.orthogonal anti dim
  refine ⟨A,C,?_⟩
  intro U X Y Z r
  have hy : finrank K Y = b-finrank K U :=
    (LinearEquiv.finrank_map_eq A X).trans (dim U)
  have hz : finrank K Z = b-finrank K U :=
    (LinearEquiv.finrank_map_eq C X).trans (dim U)
  have hi : finrank K ((U ⊓ Y) ⊓ (U ⊓ Z) : Sub b) ≤ b/3 := h U
  have hu : finrank K ((U ⊓ Y) ⊔ (U ⊓ Z) : Sub b) ≤ finrank K U :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have he := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ Y) (U ⊓ Z)
  have hx : B.orthogonal X = U := orthogonal_orthogonal nd refl U
  dsimp only [r]
  rw [hx]
  omega

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Rows
/-!
# A row of a random alternating form

Pulling back one fixed nonsingular alternating form by a uniformly
random automorphism suffices. A transvection fixing v carries any
nonzero functional annihilating v to any other.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
attribute [local instance] Fintype.ofFinite autoFinite
variable {b : ℕ}
local notation "V" => Space b

private theorem common_one (f g : Dual K V) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ u, f u = 1 ∧ g u = 1 := by
  obtain ⟨x,hx⟩ := LinearMap.surjective hf 1
  obtain ⟨y,hy⟩ := LinearMap.surjective hg 1
  have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases bit (g x) with h | h
  · rcases bit (f y) with k | k
    · exact ⟨x+y,by simp [hx,k],by simp [hy,h]⟩
    · exact ⟨y,k,hy⟩
  · exact ⟨x,hx,h⟩

theorem stabilizer (v : V) (f g : Dual K V) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfv : f v = 0) (hgv : g v = 0) :
    ∃ a : Auto V, a v = v ∧ ∀ x, f (a x) = g x := by
  obtain ⟨u,hu,hu'⟩ := common_one f g hf hg
  have hh : (g-f) u = 0 := by simp [hu,hu']
  refine ⟨LinearEquiv.transvection hh,?_,?_⟩
  · rw [LinearEquiv.transvection.apply]
    simp [hfv,hgv]
  · intro x
    rw [LinearEquiv.transvection.apply,map_add,map_smul,hu,smul_eq_mul,mul_one,
      LinearMap.sub_apply]
    abel

def row (B : LinearMap.BilinForm K V) (v : V) (g : Auto V) : Dual K V :=
  (B (g v)).comp g.toLinearMap

private theorem row_ne {B : LinearMap.BilinForm K V} (nd : B.Nondegenerate)
    {v : V} (hv : v ≠ 0) (g : Auto V) : row B v g ≠ 0 := by
  intro he
  apply hv
  apply g.injective
  rw [map_zero]
  apply nd.1
  intro x
  obtain ⟨y,rfl⟩ := g.surjective x
  exact DFunLike.congr_fun he y

theorem row_uniform (B : LinearMap.BilinForm K V) (v : V) (f g : Dual K V)
    (hf : f ≠ 0) (hg : g ≠ 0) (hfv : f v = 0) (hgv : g v = 0) :
    (∑ a : Auto V, if row B v a = g then 1 else 0) =
      ∑ a : Auto V, if row B v a = f then (1:ℕ) else 0 := by
  obtain ⟨u,hu,hfg⟩ := stabilizer v f g hf hg hfv hgv
  have eq (a : Auto V) : row B v (a*u) = g ↔ row B v a = f := by
    have shift (x) : row B v (a*u) x = row B v a (u x) := by
      change B (a (u v)) (a (u x)) = B (a v) (a (u x))
      rw [hu]
    constructor
    · intro h
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := u.surjective y
      rw [← shift,h,hfg]
    · intro h
      apply LinearMap.ext
      intro x
      rw [shift,h,hfg]
  rw [← Equiv.sum_comp (Equiv.mulRight u)
    (fun a => if row B v a = g then (1:ℕ) else 0)]
  exact sum_congr rfl fun a _ => if_congr (eq a) rfl rfl

theorem row_bound (B : LinearMap.BilinForm K V) (nd : B.Nondegenerate)
    (alt : B.IsAlt) (v : V) (hv : v ≠ 0) (f : Dual K V) :
    (2^(b-1)-1) * (∑ a : Auto V, if row B v a = f then 1 else 0) ≤ Nat.card (Auto V) := by
  let L := LinearMap.ker (Module.Dual.eval K V v)
  have dim : finrank K L = b-1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero
      ((Module.eval_apply_eq_zero_iff K v).ne.mpr hv)
    rw [Subspace.dual_finrank_eq,space_dim] at h
    unfold L
    omega
  letI : Finite (Dual K V) := Finite.of_injective (fun ℓ : Dual K V => (ℓ : V → K))
    (fun _ _ e => LinearMap.ext (congrFun e))
  let X :=  {t : L // t ≠ 0}
  have cnt : Fintype.card X = 2^(b-1)-1 := by
    change Fintype.card {t : L // t ≠ 0} = _
    rw [Fintype.card_subtype_compl]
    have c : Fintype.card L = Fintype.card K ^ finrank K L := Module.card_eq_pow_finrank (K:=K)
    rw [c,dim]
    simp [K,ZMod.card]
  by_cases ok : f ≠ 0 ∧ f v = 0
  · let z (t : X) : Dual K V := t.val.val
    have eq (t : X) : (∑ a : Auto V, if row B v a = z t then 1 else 0) =
        ∑ a : Auto V, if row B v a = f then (1:ℕ) else 0 :=
      row_uniform B v f (z t) ok.1 (fun h => t.property (Subtype.ext h)) ok.2 t.val.property
    have one (a : Auto V) : (∑ t : X, if row B v a = z t then 1 else 0) ≤ (1:ℕ) := by
      rw [sum_boole,Nat.cast_id]
      apply card_le_one.mpr
      intro t ht u hu
      exact Subtype.ext (Subtype.ext ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2))
    have h := sum_le_sum (s:=univ) fun a _ => one a
    rw [sum_comm] at h
    simp only [eq,sum_const,card_univ,smul_eq_mul,mul_one,cnt] at h
    rwa [Nat.card_eq_fintype_card]
  · have bad (a : Auto V) : row B v a ≠ f := fun e =>
      ok (e ▸ (show row B v a ≠ 0 ∧ row B v a v = 0 from ⟨row_ne nd hv a,alt _⟩))
    simp [bad]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Kernels
/-!
# Expected kernel size after adjoining one graph

The off-diagonal entries C,D can be arbitrary. For each fixed new
coordinate, the surviving old coordinates lie in one coset of ker B.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Classical
attribute [local instance] Fintype.ofFinite autoFinite
variable {b : ℕ} {X Y : Type} [AddCommGroup X] [Module K X] [Fintype X]
  [AddCommGroup Y] [Module K Y]
local notation "V" => Space b

private theorem fiber (B : X →ₗ[K] Y) (y : Y) :
    (univ.filter fun x => B x = y).card ≤ Nat.card (LinearMap.ker B) := by
  by_cases hit : ∃ x, B x = y
  · obtain ⟨x,rfl⟩ := hit
    rw [← Fintype.card_subtype,Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective
      (fun z => (⟨z.val - x,LinearMap.mem_ker.mpr (by rw [map_sub,z.property,sub_self])⟩ :
        LinearMap.ker B))
      (fun z w he => Subtype.ext (sub_left_inj.mp (show z.val - x = w.val - x from congrArg Subtype.val he)))
  · push Not at hit
    simp [hit]

private theorem numerical (hb : 6 ≤ b) :
    16*((2^(b-1)-1)+(2^b-1)) ≤ 49*(2^(b-1)-1) := by
  have hl := Nat.pow_le_pow_right (by decide : 0<2) (show 5 ≤ b-1 by omega)
  have eq : (2:ℕ)^b = 2^(b-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

theorem kernel_step (hb : 6 ≤ b) (J : LinearMap.BilinForm K V)
    (nd : J.Nondegenerate) (alt : J.IsAlt) (B : X →ₗ[K] Y)
    (C : V →ₗ[K] Y) (D : X →ₗ[K] Dual K V) :
    16 * (∑ g : Auto V, (univ.filter (fun z : X × V =>
      B z.1 = C z.2 ∧ row J z.2 g = D z.1)).card) ≤
      49 * Nat.card (Auto V) * Nat.card (LinearMap.ker B) := by
  let r : ℕ := 2^(b-1)-1
  let G := Nat.card (Auto V)
  let N := Nat.card (LinearMap.ker B)
  have rp : 0 < r := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  let f (v : V) (x : X) (g : Auto V) : ℕ :=
    if B x = C v ∧ row J v g = D x then 1 else 0
  have each (v : V) : r * (∑ x, ∑ g, f v x g) ≤ (if v=0 then r else 1)*G*N := by
    have point (x : X) :
        r * (∑ g, f v x g) ≤ if B x = C v then (if v=0 then r else 1)*G else 0 := by
      by_cases h : B x = C v
      · simp only [f,h,true_and,if_true]
        by_cases hv : v = 0
        · rw [if_pos hv]
          apply Nat.mul_le_mul_left
          unfold G
          rw [sum_boole,Nat.cast_id,Nat.card_eq_fintype_card]
          exact card_le_univ _
        · rw [if_neg hv,one_mul]
          exact row_bound J nd alt v hv (D x)
      · simp [f,h]
    rw [mul_sum]
    refine (sum_le_sum (fun x _ => point x)).trans ?_
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (fiber B _)
  have hs : ∑ v : V, (if v=0 then r else 1) = r+(2^b-1) := by
    rw [sum_ite,sum_const,sum_const]
    have cnt := card_filter_add_card_filter_not (s:=univ) (p:=fun v : V => v=0)
    have he : (univ.filter (fun v : V => v=0)) = {0} := by ext; simp
    have hc : Fintype.card (Space b) = 2^b := by simp [Space,K,ZMod.card]
    rw [he,card_singleton,card_univ,hc] at cnt
    rw [he,card_singleton,smul_eq_mul,smul_eq_mul,mul_one,one_mul]
    omega
  let fsum := ∑ v, ∑ x, ∑ g, f v x g
  have hsum : r * fsum ≤ (r+(2^b-1))*G*N := by
    have h := sum_le_sum (s:=univ) fun v _ => each v
    rw [← mul_sum,← sum_mul,← sum_mul,hs] at h
    exact h
  have eq (g : Auto V) :
      (univ.filter (fun z : X × V => B z.1 = C z.2 ∧ row J z.2 g = D z.1)).card =
      ∑ v, ∑ x, f v x g := by
    rw [sum_comm,← Fintype.sum_prod_type (f:=fun z : X × V => f z.2 z.1 g)]
    simp only [f,sum_boole,Nat.cast_id]
  have comm : ∑ g, ∑ v, ∑ x, f v x g = fsum := by
    unfold fsum
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_comm
  simp_rw [eq]
  rw [comm]
  apply Nat.le_of_mul_le_mul_left _ rp
  change r*(16*fsum) ≤ r*(49*G*N)
  calc
    _ = 16*(r*fsum) := by ring
    _ ≤ 16*((r+(2^b-1))*G*N) := Nat.mul_le_mul_left _ hsum
    _ = 16*(r+(2^b-1))*G*N := by ring
    _ ≤ 49*r*G*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (numerical hb))
    _ = _ := by ring

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Graph
/-!
# Restriction to a subset of graphs

The coordinates outside the subset are constrained to vanish. This keeps
the ambient vector space fixed when one more graph is added. Each matrix
entry of the interaction takes values in the dual of the receiving block.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {b : ℕ}
local notation "V" => Space b
local notation "I" => Fin 6

abbrev Interaction (b : ℕ) := Fin 6 → Fin 6 → Space b →ₗ[K] Dual K (Space b)

variable (J : LinearMap.BilinForm K (Space b)) (M : Interaction b)

def incoming (t : Finset I) (i : I) : (I → V) →ₗ[K] Dual K V where
  toFun x := ∑ j ∈ t, M i j (x j)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [smul_sum]

def outgoing (t : Finset I) (i : I) : V →ₗ[K] (I → V) × (I → Dual K V) where
  toFun v := (0,fun j => if j ∈ t then M j i v else 0)
  map_add' v w := by
    refine Prod.ext (by simp) ?_
    funext j
    by_cases h : j ∈ t <;> simp [h]
  map_smul' a v := by
    refine Prod.ext (by simp) ?_
    funext j
    by_cases h : j ∈ t <;> simp [h]

def graph (t : Finset I) (h : I → Auto V) : (I → V) →ₗ[K] (I → V) × (I → Dual K V) where
  toFun x := (fun i => if i ∈ t then 0 else x i,
    fun i => if i ∈ t then row J (x i) (h i) - incoming M t i x else 0)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : i ∈ t <;> simp [hi]
    · funext i
      by_cases hi : i ∈ t
      · simp [hi,row,LinearMap.add_comp]
        abel
      · simp [hi]
  map_smul' a x := by
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : i ∈ t <;> simp [hi]
    · funext i
      by_cases hi : i ∈ t <;> simp [hi,row,smul_sub,LinearMap.smul_comp]

def kernelSize (t : Finset I) (h : I → Auto V) := Nat.card (LinearMap.ker (graph J M t h))

theorem graph_mem (t : Finset I) (h : I → Auto V) (x : I → V) :
    x ∈ LinearMap.ker (graph J M t h) ↔
      (∀ i, i ∉ t → x i = 0) ∧
      ∀ i ∈ t, row J (x i) (h i) = incoming M t i x := by
  rw [LinearMap.mem_ker]
  change (_,_) = ((0:I → V), (0:I → Dual K V)) ↔ _
  rw [Prod.mk.injEq,funext_iff,funext_iff]
  apply and_congr
  · exact forall_congr' fun i => by by_cases hi : i ∈ t <;> simp [hi]
  · exact forall_congr' fun i => by by_cases hi : i ∈ t <;> simp [hi,sub_eq_zero]

theorem small_graph (nd : J.Nondegenerate) (diag : ∀ i, M i i = 0)
    (t : Finset I) (ht : t.card ≤ 1) (h : I → Auto V) : kernelSize J M t h = 1 := by
  have z : LinearMap.ker (graph J M t h) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨out,ins⟩ := (graph_mem J M t h x).mp hx
    change x = 0
    funext i
    by_cases hi : i ∈ t
    · have eq : t = {i} := by
        ext j
        exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp ht j hj i hi),
          fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
      have r := ins i hi
      have hz : row J (x i) (h i) = 0 := by simpa [incoming,eq,diag] using r
      apply (h i).injective
      rw [Pi.zero_apply,map_zero]
      apply nd.1
      intro y
      obtain ⟨w,rfl⟩ := (h i).surjective y
      exact DFunLike.congr_fun hz w
    · exact out i hi
  unfold kernelSize
  rw [z]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Adjoin
/-! Exposing one of the six independent basis changes. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset Function
open scoped Classical
attribute [local instance] Fintype.ofFinite autoFinite
variable {b : ℕ}
local notation "V" => Space b
local notation "I" => Fin 6

variable (J : LinearMap.BilinForm K (Space b)) (M : Interaction b)

private theorem split_row (t : Finset I) (i : I) (hi : i ∉ t) (j : I) (x : I → V) :
    incoming M (insert i t) j x = M j i (x i) + incoming M t j (update x i 0) := by
  simp only [incoming,LinearMap.coe_mk,AddHom.coe_mk,sum_insert hi]
  exact congrArg _ (sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_of_not_mem hk hi)])

private theorem split_graph (diag : ∀ i, M i i = 0)
    (t : Finset I) (i : I) (hi : i ∉ t) (h : I → Auto V) (g : Auto V)
    (x : I → V) (hx : x ∈ LinearMap.ker (graph J M (insert i t) (update h i g))) :
    graph J M t h (update x i 0) = outgoing M t i (x i) ∧
      row J (x i) g = incoming M t i (update x i 0) := by
  obtain ⟨out,ins⟩ := (graph_mem J M _ _ _).mp hx
  constructor
  · apply Prod.ext
    · funext j
      by_cases hj : j ∈ t
      · simp [graph,outgoing,hj]
      by_cases e : j = i
      · simp [graph,outgoing,e,hi]
      simp [graph,outgoing,hj,e,out j (by simp [e,hj])]
    · funext j
      by_cases hj : j ∈ t
      · have ne := ne_of_mem_of_not_mem hj hi
        have eq := ins j (mem_insert_of_mem hj)
        rw [update_of_ne ne,split_row M t i hi] at eq
        simp [graph,outgoing,hj,update_of_ne ne,eq]
      simp [graph,outgoing,hj]
  · have eq := ins i (mem_insert_self i t)
    simpa only [update_self,split_row M t i hi,diag,LinearMap.zero_apply,zero_add] using eq

theorem graph_step (hb : 6 ≤ b) (nd : J.Nondegenerate) (alt : J.IsAlt)
    (diag : ∀ i, M i i = 0) (t : Finset I) (i : I) (hi : i ∉ t) (h : I → Auto V) :
    16 * (∑ g : Auto V, kernelSize J M (insert i t) (update h i g)) ≤
      49 * Nat.card (Auto V) * kernelSize J M t h := by
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
    (kernel_step hb J nd alt (graph J M t h) (outgoing M t i) (incoming M t i))
  intro g _
  unfold kernelSize
  rw [← Fintype.card_subtype,Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (fun x =>
    ⟨(update x.val i 0, x.val i),split_graph J M diag t i hi h g x.val x.property⟩)
  intro x y he
  obtain ⟨ha,hb'⟩ := Prod.mk.inj (congrArg Subtype.val he)
  apply Subtype.ext
  funext j
  by_cases e : j = i
  · exact e.symm ▸ hb'
  · simpa only [update_of_ne e] using congrFun ha j

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.WeightSum
/-! The estimate for two controls and six graphs in Appendix A.4. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset

private theorem subsets (n : ℕ) (x : ℝ) :
    ∑ t : Finset (Fin n), x^t.card = (1+x)^n := by
  simpa [powerset_univ] using
    (prod_one_add (f:=fun _ : Fin n => x) univ).symm

private theorem graphs :
    ∑ t : Finset (Fin 6), (1/8:ℝ)^t.card * (7/4:ℝ)^(t.card-1) =
      1 + (4/7:ℝ) * ((1+7/32:ℝ)^6-1) := by
  have one (t : Finset (Fin 6)) :
      (1/8:ℝ)^t.card * (7/4:ℝ)^(t.card-1) =
        4/7 * (7/32:ℝ)^t.card + if t = ∅ then 3/7 else 0 := by
    by_cases h : t = ∅
    · subst t; norm_num
    rw [if_neg h,add_zero,show (7/32:ℝ) = (1/8)*(7/4) by norm_num,mul_pow]
    have he : t.card = (t.card-1)+1 := (Nat.sub_add_cancel
      (card_pos.mpr (nonempty_iff_ne_empty.mpr h))).symm
    rw [show (7/4:ℝ)^t.card = (7/4:ℝ)^(t.card-1)*(7/4) by
      rw [← pow_succ,← he]]
    ring
  simp_rw [one]
  rw [sum_add_distrib,← mul_sum,subsets,sum_ite_eq',if_pos (mem_univ _)]
  ring

theorem weight_sum :
    (∑ s : Finset (Fin 2), ∑ t : Finset (Fin 6),
      (1/8:ℝ)^(s.card+t.card) * (7/4:ℝ)^(t.card-1)) < 3 := by
  simp_rw [pow_add,mul_assoc,← mul_sum,graphs]
  rw [← sum_mul,subsets]
  norm_num

private theorem sqrt_sum {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : ℝ) (ha : 0 < a) (h : ∑ i, x i ≤ Fintype.card I * a^2) :
    ∑ i, Real.sqrt (x i) ≤ Fintype.card I * a := by
  have e (i : I) : Real.sqrt (x i) * (2*a) ≤ x i + a^2 := by
    nlinarith only [sq_nonneg (Real.sqrt (x i)-a),Real.sq_sqrt (hx i)]
  have hs := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2*a)).mp
  linarith only [h,hs]

theorem good_seed {I : Type} [Fintype I] [Nonempty I]
    (size : I → Finset (Fin 2) → Finset (Fin 6) → ℕ)
    (bound : ∀ s t, ∑ i, (size i s t:ℝ) ≤ Fintype.card I * (49/16:ℝ)^(t.card-1)) :
    ∃ i, (∑ s : Finset (Fin 2), ∑ t : Finset (Fin 6),
      (1/8:ℝ)^(s.card+t.card) * Real.sqrt (size i s t)) < 3 := by
  have per (s : Finset (Fin 2)) (t : Finset (Fin 6)) :
      (∑ i, (1/8:ℝ)^(s.card+t.card) * Real.sqrt (size i s t)) ≤
        Fintype.card I * ((1/8:ℝ)^(s.card+t.card) * (7/4:ℝ)^(t.card-1)) := by
    rw [← mul_sum,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sqrt_sum _ (fun _ => Nat.cast_nonneg _) _ (by positivity)
    rw [← pow_mul,mul_comm _ 2,pow_mul,show (7/4:ℝ)^2 = 49/16 by norm_num]
    exact bound s t
  by_contra! all
  have lo := sum_le_sum (s:=univ) fun i _ => all i
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at lo
  have hi := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ) fun t _ => per s t
  simp only [← mul_sum] at hi
  refine (mul_lt_mul_of_pos_left weight_sum (by positivity : 0 < (Fintype.card I:ℝ))).not_ge
    (lo.trans (le_trans ?_ hi))
  refine le_of_eq (sum_congr rfl fun s _ => ?_)
  rw [sum_comm]
  simp only [mul_sum]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.GraphAverage
/-!
# A single choice of six alternating forms

The interaction matrix may depend arbitrarily on the selected controls.
The random changes of basis are shared by all 256 subsets of blocks.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset Function
open scoped Classical

private theorem resample {I G : Type} [Fintype I] [Fintype G] [DecidableEq I]
    (i : I) (f : (I → G) → ℕ) :
    (∑ h : I → G, ∑ g : G, f (update h i g)) = Fintype.card G * ∑ h, f h := by
  let swap (z : (I → G) × G) := (update z.1 i z.2, z.1 i)
  have hs : Involutive swap := by intro z; simp [swap]
  have e := Equiv.sum_comp (show (I → G) × G ≃ (I → G) × G from ⟨swap,swap,hs,hs⟩)
    (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [sum_const,card_univ,smul_eq_mul,← mul_sum] at e
  exact e

attribute [local instance] Fintype.ofFinite autoFinite
variable {b : ℕ}
local notation "V" => Space b
local notation "I" => Fin 6

theorem graph_mean (hb : 6 ≤ b) (J : LinearMap.BilinForm K V)
    (nd : J.Nondegenerate) (alt : J.IsAlt) (M : Interaction b)
    (diag : ∀ i, M i i = 0) (t : Finset I) :
    ∑ h : I → Auto V, (kernelSize J M t h:ℝ) ≤
      Fintype.card (I → Auto V) * (49/16:ℝ)^(t.card-1) := by
  have small (s : Finset I) (hs : s.card ≤ 1) :
      ∑ h : I → Auto V, (kernelSize J M s h:ℝ) ≤
        Fintype.card (I → Auto V) * (49/16:ℝ)^(s.card-1) := by
    simp [small_graph J M nd diag s hs,Nat.sub_eq_zero_of_le hs]
  induction t using Finset.induction_on with
  | empty => exact small _ (by simp)
  | @insert i t hi ih =>
    by_cases h0 : t.card = 0
    · exact small _ (by simp [card_insert_of_notMem hi,h0])
    have h := sum_le_sum (s:=univ) fun a _ => graph_step J M hb nd alt diag t i hi a
    rw [← mul_sum,resample,← mul_sum,Nat.card_eq_fintype_card,
      ← mul_assoc,mul_comm 16, mul_comm 49,mul_assoc,mul_assoc] at h
    have h' := Nat.le_of_mul_le_mul_left h Fintype.card_pos
    have step : 16 * (∑ a, (kernelSize J M (insert i t) a:ℝ)) ≤
        49 * ∑ a, (kernelSize J M t a:ℝ) := by exact_mod_cast h'
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel,
      show (49/16:ℝ)^t.card = (49/16:ℝ)^(t.card-1)*(49/16) by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    linarith only [ih,step]

theorem graph_seed (hb : 6 ≤ b) (J : LinearMap.BilinForm K V)
    (nd : J.Nondegenerate) (alt : J.IsAlt)
    (M : Finset (Fin 2) → Interaction b) (diag : ∀ s i, M s i i = 0) :
    ∃ h : I → Auto V, (∑ s : Finset (Fin 2), ∑ t : Finset I,
      (1/8:ℝ)^(s.card+t.card) * Real.sqrt (kernelSize J (M s) t h)) < 3 :=
  good_seed (fun h s t => kernelSize J (M s) t h)
    fun s t => graph_mean hb J nd alt _ (diag s) t

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Coordinates
/-!
# The two control blocks and six graph blocks

The coordinates of a label are independent even if the associated
operators fail to commute. The physical control labels are obtained
by adding the control parities of the six graph components.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
abbrev Control (b : ℕ) := Space (2*b)
abbrev Labels (b : ℕ) := (Fin 2 → Control b) × (Fin 6 → Space b)
abbrev Block := Fin 2 ⊕ Fin 6
abbrev Parities (b : ℕ) := Fin 2 → Fin 6 → Space b →ₗ[K] Control b
abbrev Controls (b : ℕ) := Fin 2 → LinearMap.BilinForm K (Control b)

variable {b : ℕ}

def selected (b : ℕ) (s : Finset (Fin 2)) (t : Finset (Fin 6)) : Submodule K (Labels b) where
  carrier := {z | (∀ k, k ∉ s → z.1 k = 0) ∧ ∀ j, j ∉ t → z.2 j = 0}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hy⟩ ⟨hx',hy'⟩
    exact ⟨fun k h => by simp [hx k h,hx' k h],fun j h => by simp [hy j h,hy' j h]⟩
  smul_mem' := by
    rintro a x ⟨hx,hy⟩
    exact ⟨fun k h => by simp [hx k h],fun j h => by simp [hy j h]⟩

theorem selected_iff (z : Labels b) (s : Finset (Fin 2)) (t : Finset (Fin 6)) :
    z ∈ selected b s t ↔
      (∀ k, k ∉ s → z.1 k = 0) ∧ ∀ j, j ∉ t → z.2 j = 0 := Iff.rfl

def blocks (z : Labels b) : Finset Block :=
  (univ.filter (fun k => z.1 k ≠ 0)).disjSum (univ.filter (fun j => z.2 j ≠ 0))

theorem supported (u : Finset Block) (z : Labels b) :
    z ∈ selected b u.toLeft u.toRight ↔ blocks z ⊆ u := by
  rw [selected_iff]
  constructor
  · rintro ⟨h,k⟩ (i|i) hi
    · by_contra hn
      simp [blocks,h i (by simpa using hn)] at hi
    · by_contra hn
      simp [blocks,k i (by simpa using hn)] at hi
  · intro h
    constructor
    · intro i hi
      by_contra hn
      apply hi
      simpa using (h (show Sum.inl i ∈ blocks z by simp [blocks,hn]))
    · intro i hi
      by_contra hn
      apply hi
      simpa using (h (show Sum.inr i ∈ blocks z by simp [blocks,hn]))

def physical (L : Parities b) (k : Fin 2) : Labels b →ₗ[K] Control b where
  toFun z := z.1 k + ∑ j, L k j (z.2 j)
  map_add' x y := by simp [sum_add_distrib]; abel
  map_smul' a x := by simp [smul_sum,smul_add]

def target (h : Fin 6 → Auto (Space b)) (j : Fin 6) : Labels b →ₗ[K] Space b where
  toFun z := h j (z.2 j)
  map_add' x y := by simp
  map_smul' a x := by simp

def commutation (D : Controls b) (J : LinearMap.BilinForm K (Space b)) (L : Parities b)
    (h : Fin 6 → Auto (Space b)) : LinearMap.BilinForm K (Labels b) :=
  (∑ k, (D k).flip.compl₁₂ (physical L k) (physical L k)) +
    ∑ j, J.flip.compl₁₂ (target h j) (target h j)

theorem commutation_apply (D : Controls b) (J : LinearMap.BilinForm K (Space b)) (L : Parities b)
    (h : Fin 6 → Auto (Space b)) (x z : Labels b) :
    commutation D J L h x z =
      (∑ k, D k (physical L k z) (physical L k x)) +
      ∑ j, J (h j (z.2 j)) (h j (x.2 j)) := by
  simp only [commutation,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.compl₁₂_apply,
    target,LinearMap.coe_mk,AddHom.coe_mk]
  rfl

theorem commutation_alt (D : Controls b) (J : LinearMap.BilinForm K (Space b))
    (L : Parities b) (h : Fin 6 → Auto (Space b)) (da : ∀ k, (D k).IsAlt) (ja : J.IsAlt) :
    (commutation D J L h).IsAlt := by
  intro x
  rw [commutation_apply]
  exact add_eq_zero_iff_eq_neg.mpr (by
    rw [sum_eq_zero (fun k _ => da k (physical L k x)),sum_eq_zero (fun j _ => ja (h j (x.2 j))),neg_zero])

def interaction (D : Controls b) (L : Parities b) (s : Finset (Fin 2)) : Interaction b :=
  fun i j => -∑ k ∈ sᶜ, (D k).compl₁₂ (L k j) (L k i)

theorem interaction_diag (D : Controls b) (L : Parities b)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0) (s : Finset (Fin 2)) (i : Fin 6) :
    interaction D L s i i = 0 := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simp [interaction,LinearMap.sum_apply,iso]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Eliminate
/-! Determine the selected controls and remove them from the radical equations. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {b : ℕ} (D : Controls b) (J : LinearMap.BilinForm K (Space b))
  (L : Parities b) (h : Fin 6 → Auto (Space b))
  (s : Finset (Fin 2)) (t : Finset (Fin 6)) (z : Labels b)

theorem physical_zero (nd : ∀ k, (D k).Nondegenerate)
    (orth : ∀ x ∈ selected b s t, commutation D J L h x z = 0)
    (k : Fin 2) (hk : k ∈ s) : physical L k z = 0 := by
  apply (nd k).1
  intro u
  let x : Labels b := ((fun j => if j=k then u else 0),0)
  have hx : x ∈ selected b s t := by
    refine ⟨fun j hj => ?_,fun _ _ => rfl⟩
    exact if_neg (ne_of_mem_of_not_mem hk hj).symm
  have eq := orth x hx
  rw [commutation_apply] at eq
  have e (j) : physical L j x = (if j=k then u else 0) := by simp [physical,x]
  simp only [e] at eq
  rw [sum_eq_single k] at eq
  · simpa [x] using eq
  · intro j _ hj; simp [hj]
  · simp

theorem graph_equation
    (orth : ∀ x ∈ selected b s t, commutation D J L h x z = 0)
    (i : Fin 6) (hi : i ∈ t) (v : Space b) :
    (∑ k, D k (physical L k z) (L k i v)) + row J (z.2 i) (h i) v = 0 := by
  let x : Labels b := (0,(fun j => if j=i then v else 0))
  have hx : x ∈ selected b s t := by
    refine ⟨fun _ _ => rfl,fun j hj => ?_⟩
    exact if_neg (ne_of_mem_of_not_mem hi hj).symm
  have e (k) : physical L k x = L k i v := by
    change 0 + (∑ j, L k j (if j=i then v else 0)) = _
    rw [zero_add,sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have eq := orth x hx
  rw [commutation_apply] at eq
  simp only [e] at eq
  have g : (∑ j, J (h j (z.2 j)) (h j (x.2 j))) = row J (z.2 i) (h i) v := by
    rw [sum_eq_single i]
    · simp [row,x]
    · intro j _ hj; simp [x,hj]
    · simp
  rwa [g] at eq

theorem schur_row (hz : z ∈ selected b s t)
    (zero : ∀ k ∈ s, physical L k z = 0) (i : Fin 6) (v : Space b) :
    incoming (interaction D L s) t i z.2 v =
      -(∑ k, D k (physical L k z) (L k i v)) := by
  have eq (k : Fin 2) (hk : k ∈ sᶜ) : physical L k z = ∑ j ∈ t, L k j (z.2 j) := by
    change z.1 k + (∑ j, L k j (z.2 j)) = _
    rw [hz.1 _ (mem_compl.mp hk),zero_add]
    exact (sum_subset (subset_univ t) fun j _ hj => by rw [hz.2 _ hj,map_zero]).symm
  have sub : (∑ k ∈ sᶜ, D k (physical L k z) (L k i v)) =
      ∑ k, D k (physical L k z) (L k i v) := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    simp [zero k (by simpa using hk)]
  rw [← sub]
  simp only [incoming,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,interaction,
    LinearMap.neg_apply,LinearMap.compl₁₂_apply,sum_neg_distrib]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun k hk => by rw [eq k hk,map_sum,LinearMap.sum_apply]

theorem eliminate (nd : ∀ k, (D k).Nondegenerate) (hz : z ∈ selected b s t)
    (orth : ∀ x ∈ selected b s t, commutation D J L h x z = 0) :
    z.2 ∈ LinearMap.ker (graph J (interaction D L s) t h) := by
  rw [graph_mem]
  refine ⟨hz.2,fun i hi => ?_⟩
  apply LinearMap.ext
  intro v
  rw [schur_row D L s t z hz (physical_zero D J L h s t z nd orth)]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact graph_equation D J L h s t z orth i hi v)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Subspaces
/-! Number of labels in the radical of a restricted bilinear form. -/
noncomputable section
namespace EntanglementCost.Binary
variable {V : Type} [AddCommGroup V] [Module K V]

def radCard (B : LinearMap.BilinForm K V) (S : Submodule K V) :=
  Nat.card {z : S // ∀ x : S, B x.val z.val = 0}

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.BlockSize
/-! Sizes of coordinate subspaces and their radicals. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Classical

def bits (b : ℕ) : Block → ℕ := Sum.elim (fun _ => b) (fun _ => b/2)

def enumerate (b : ℕ) (s : Finset (Fin 2)) (t : Finset (Fin 6)) :
    selected b s t ≃ (s → Control b) × (t → Space b) where
  toFun z := (fun k => z.val.1 k.val,fun i => z.val.2 i.val)
  invFun a := ⟨(fun k => if hk : k ∈ s then a.1 ⟨k,hk⟩ else 0,
    fun i => if hi : i ∈ t then a.2 ⟨i,hi⟩ else 0),
    ⟨fun k hk => dif_neg hk,fun i hi => dif_neg hi⟩⟩
  left_inv z := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · funext k
      by_cases hk : k ∈ s
      · exact dif_pos hk
      · exact (dif_neg hk).trans (z.property.1 k hk).symm
    · funext i
      by_cases hi : i ∈ t
      · exact dif_pos hi
      · exact (dif_neg hi).trans (z.property.2 i hi).symm
  right_inv a := by
    exact Prod.ext (funext fun k => dif_pos k.property) (funext fun i => dif_pos i.property)

theorem selected_size {b : ℕ} (even : Even b) (u : Finset Block) :
    Nat.card (selected b u.toLeft u.toRight) = (∏ i ∈ u, 2^bits b i)^2 := by
  have eq : (∏ i ∈ u, (2:ℕ)^bits b i) =
      (2^b)^u.toLeft.card * (2^(b/2))^u.toRight.card := by
    conv => lhs; arg 1; rw [← toLeft_disjSum_toRight (u:=u)]
    simp [prod_disjSum,bits]
  rw [eq, Nat.card_congr (enumerate _ _ _),Nat.card_prod,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,mul_pow]
  simp only [Control,Space,K,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card,← pow_mul]
  obtain ⟨k,hk⟩ := even
  rw [show b/2 = k by omega,hk]
  ring

theorem radical_power {V : Type} [AddCommGroup V] [Module K V] [Fintype V]
    (B : LinearMap.BilinForm K V) (S : Submodule K V) :
    radCard B S = 2 ^ finrank K (LinearMap.ker (B.restrict S).flip) := by
  let e : {z : S // ∀ x : S, B x.val z.val = 0} ≃ LinearMap.ker (B.restrict S).flip :=
    { toFun := fun z => ⟨z.val,LinearMap.mem_ker.mpr (LinearMap.ext z.property)⟩
      invFun := fun z => ⟨z.val,fun x => DFunLike.congr_fun (LinearMap.mem_ker.mp z.property) x⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  rw [radCard,Nat.card_congr e,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=K)]
  simp [K,ZMod.card]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.BlockSeed
/-! A bound on the actual radicals of the eight-block commutation form. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical
variable {b : ℕ} (D : Controls b) (J : LinearMap.BilinForm K (Space b))
  (L : Parities b)

theorem radical_bound (nd : ∀ k, (D k).Nondegenerate) (h : Fin 6 → Auto (Space b))
    (s : Finset (Fin 2)) (t : Finset (Fin 6)) :
    radCard (commutation D J L h) (selected b s t) ≤
      kernelSize J (interaction D L s) t h := by
  let R := {z : selected b s t //
    ∀ x : selected b s t, commutation D J L h x.val z.val = 0}
  have orth (z : R) : ∀ x ∈ selected b s t, commutation D J L h x z.val.val = 0 :=
    fun x hx => z.property ⟨x,hx⟩
  let f (z : R) : LinearMap.ker (graph J (interaction D L s) t h) :=
    ⟨z.val.val.2,eliminate D J L h s t z.val.val nd z.val.property (orth z)⟩
  refine Nat.card_le_card_of_injective f ?_
  intro z w he
  have g : z.val.val.2 = w.val.val.2 := congrArg Subtype.val he
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ g))
  funext k
  by_cases hk : k ∈ s
  · have eq := (physical_zero D J L h s t z.val.val nd (orth z) k hk).trans
      (physical_zero D J L h s t w.val.val nd (orth w) k hk).symm
    simp only [physical,LinearMap.coe_mk,AddHom.coe_mk,g] at eq
    exact add_right_cancel eq
  · exact (z.val.property.1 _ hk).trans (w.val.property.1 _ hk).symm

theorem block_seed (hb : 6 ≤ b) (nd : ∀ k, (D k).Nondegenerate)
    (jn : J.Nondegenerate) (ja : J.IsAlt)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0) :
    ∃ h : Fin 6 → Auto (Space b), (∑ u : Finset Block,
      ((8:ℝ)^u.card)⁻¹ * Real.sqrt (radCard (commutation D J L h)
        (selected b u.toLeft u.toRight))) < 3 := by
  obtain ⟨h,hh⟩ := graph_seed hb J jn ja (interaction D L) (interaction_diag D L iso)
  refine ⟨h,lt_of_le_of_lt ?_ hh⟩
  rw [← Equiv.sum_comp (Finset.sumEquiv (α:=Fin 2) (β:=Fin 6)).symm.toEquiv
    (fun u => ((8:ℝ)^u.card)⁻¹ * Real.sqrt (radCard (commutation D J L h)
      (selected b u.toLeft u.toRight))), Fintype.sum_prod_type]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  rw [show (Finset.sumEquiv.symm.toEquiv (s,t)) = s.disjSum t by rfl]
  simp only [card_disjSum,toLeft_disjSum,toRight_disjSum,
    one_div,inv_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (radical_bound D J L nd h s t))

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Invertible
/-! The change of Pauli coordinates is nonsingular, including the controls. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {b : ℕ}

theorem commutation_nd (D : Controls b) (J : LinearMap.BilinForm K (Space b))
    (L : Parities b) (h : Fin 6 → Auto (Space b)) (da : ∀ k, (D k).IsAlt) (ja : J.IsAlt)
    (dn : ∀ k, (D k).Nondegenerate) (jn : J.Nondegenerate) :
    (commutation D J L h).Nondegenerate := by
  have alt := commutation_alt D J L h da ja
  apply alt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro z hz
  have orth : ∀ x ∈ selected b univ univ, commutation D J L h x z = 0 :=
    fun x _ => alt.isRefl _ _ (hz x)
  have pc (k : Fin 2) := physical_zero D J L h univ univ z dn orth k (mem_univ _)
  have gz : z.2 = 0 := by
    funext i
    apply (h i).injective
    rw [Pi.zero_apply,map_zero]
    apply jn.1
    intro v
    obtain ⟨w,rfl⟩ := (h i).surjective v
    have eq := graph_equation D J L h univ univ z orth i (mem_univ _) w
    simpa [pc,row] using eq
  exact Prod.ext (funext fun k => by simpa [physical,gz] using pc k) gz

theorem label_card (b : ℕ) : Fintype.card (Labels b) = (2^(5*b))^2 := by
  simp only [Labels,Space,Control,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    K,ZMod.card,← pow_mul,← pow_add]
  ring

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Axes
/-! Standard binary symplectic coordinates and the three product Pauli axes. -/
noncomputable section
namespace EntanglementCost.Binary
open Module LinearMap.BilinForm
open scoped Matrix Classical
variable {b n : ℕ}

def dot (b : ℕ) : LinearMap.BilinForm K (Space b) := dotProductBilin K K

theorem dot_refl (b : ℕ) : (dot b).IsRefl := by
  intro x y h
  change y ⬝ᵥ x = 0
  rw [dotProduct_comm]
  exact h

theorem dot_nd (b : ℕ) : (dot b).Nondegenerate := by
  apply (dot_refl b).nondegenerate_iff_separatingLeft.mpr
  intro x hx
  funext i
  exact (dotProduct_single_one x i).symm.trans (hx _)

def decode (b n : ℕ) (h : n = 2*b) : Space n ≃ₗ[K] Space b × Space b :=
  LinearEquiv.ofFinrankEq _ _ (by rw [space_dim,finrank_prod,space_dim]; omega)

def symplectic (e : Space n ≃ₗ[K] Space b × Space b) : LinearMap.BilinForm K (Space n) :=
  let l := (LinearMap.fst K (Space b) (Space b)).comp e.toLinearMap
  let r := (LinearMap.snd K (Space b) (Space b)).comp e.toLinearMap
  (dot b).compl₁₂ l r - (dot b).compl₁₂ r l

theorem symplectic_apply (e : Space n ≃ₗ[K] Space b × Space b) (x y : Space n) :
    symplectic e x y = dot b (e x).1 (e y).2 - dot b (e x).2 (e y).1 := rfl

theorem symplectic_alt (e : Space n ≃ₗ[K] Space b × Space b) : (symplectic e).IsAlt := by
  intro x
  rw [symplectic_apply,sub_eq_zero]
  exact dotProduct_comm (e x).1 (e x).2

theorem symplectic_nd (e : Space n ≃ₗ[K] Space b × Space b) :
    (symplectic e).Nondegenerate := by
  apply (symplectic_alt e).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply e.injective
  rw [map_zero]
  apply Prod.ext
  · apply (dot_nd b).1
    intro y
    simpa [symplectic_apply] using hx (e.symm (0,y))
  · apply (dot_nd b).1
    intro y
    simpa [symplectic_apply] using hx (e.symm (y,0))

def controlForm (b : ℕ) : LinearMap.BilinForm K (Control b) :=
  symplectic (decode b (2*b) rfl)

def targetForm (b : ℕ) (even : Even b) : LinearMap.BilinForm K (Space b) :=
  symplectic (decode (b/2) b (by obtain ⟨k,hk⟩ := even; omega))

def axis (l : Fin 3) : Space b →ₗ[K] Control b :=
  (decode b (2*b) rfl).symm.toLinearMap.comp
    ((if l = 1 then 0 else LinearMap.id).prod (if l = 0 then 0 else LinearMap.id))

theorem axis_apply (l : Fin 3) (x : Space b) :
    decode b (2*b) rfl (axis l x) =
      (if l = 1 then 0 else x,if l = 0 then 0 else x) := by
  by_cases h : l = 1 <;> by_cases h' : l = 0 <;> simp [axis,h,h']

theorem axis_pair (l r : Fin 3) (x y : Space b) :
    controlForm b (axis l x) (axis r y) = if l = r then 0 else dot b x y := by
  have neg (a : K) : -a = a := by revert a; decide
  rw [controlForm,symplectic_apply,axis_apply,axis_apply]
  fin_cases l <;> fin_cases r <;> norm_num [neg]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Settings
/-! The rank condition and the six choices of measured parities. -/
noncomputable section
namespace EntanglementCost.Binary
open Module
variable {b : ℕ}

def rankCondition (A C : Auto (Space b)) : Prop :=
  ∀ U : Sub b,
    let X := (dot b).orthogonal U
    let Y := X.map A.toLinearMap
    let Z := X.map C.toLinearMap
    let r := fun D E : Sub b => finrank K E - finrank K ((dot b).orthogonal D ⊓ E : Sub b)
    10*b ≤ 18*finrank K U + 6*(r X Y + r X Z + r Y Z)

def setting : Fin 6 ≃ Fin 2 × Fin 3 := (finProdFinEquiv (m:=2) (n:=3)).symm

def firstAxis (i : Fin 6) : Fin 3 := (setting i).1.castSucc

def secondAxis (i : Fin 6) : Fin 3 := (setting i).2 + firstAxis i

/-- Coefficient vectors transform by the transpose of the map on outcomes. -/
def coefficients (A C : Auto (Space b)) (l : Fin 3) : Auto (Space b) :=
  if l = 0 then LinearEquiv.refl K _ else if l = 1 then A else C

def parities (A C : Auto (Space b)) : Parities b :=
  fun k i => if k = 0 then axis (firstAxis i) else
    (axis (secondAxis i)).comp (coefficients A C (setting i).2).toLinearMap

theorem parities_iso (A C : Auto (Space b)) (k : Fin 2) (i : Fin 6) (v w : Space b) :
    controlForm b (parities A C k i v) (parities A C k i w) = 0 := by
  by_cases h : k = 0 <;> simp [parities,h,axis_pair]

def binaryForm (even : Even b) (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b)) :=
  commutation (fun _ => controlForm b) (targetForm b even) (parities A C) h

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.BlockDef
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical
variable {b : ℕ}

def blockSpace (b : ℕ) (i : Block) :=
  selected b ({i}:Finset Block).toLeft ({i}:Finset Block).toRight

theorem block_mem (i : Block) (v : Labels b) : v ∈ blockSpace b i ↔ blocks v ⊆ {i} :=
  supported _ _

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Single
/-! The eight individual blocks are nondegenerate. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical
variable {b : ℕ}

theorem block_size (even : Even b) (i : Block) :
    Fintype.card (blockSpace b i) = (2^bits b i)^2 := by
  rw [← Nat.card_eq_fintype_card,blockSpace,selected_size even,prod_singleton]

theorem block_nd (D : Controls b) (J : LinearMap.BilinForm K (Space b))
    (L : Parities b) (h : Fin 6 → Auto (Space b))
    (dn : ∀ k, (D k).Nondegenerate) (da : ∀ k, (D k).IsAlt)
    (jn : J.Nondegenerate) (ja : J.IsAlt)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0) (i : Block) :
    ((commutation D J L h).restrict (blockSpace b i)).Nondegenerate := by
  let B := commutation D J L h
  let S := blockSpace b i
  let s := ({i}:Finset Block).toLeft
  let t := ({i}:Finset Block).toRight
  have small : radCard B S ≤ 1 := by
    have ht : t.card ≤ 1 := card_toRight_le.trans_eq (card_singleton i)
    exact (radical_bound D J L dn h s t).trans_eq
      (small_graph J _ jn (interaction_diag D L iso s) t ht h)
  let R := {z : S // ∀ x : S, B x.val z.val = 0}
  have zero : ∀ x : S, B x.val (0:S).val = 0 := by simp
  letI : Nonempty R := ⟨⟨0,zero⟩⟩
  have eq : Nat.card R = 1 := le_antisymm small (Nat.card_pos (α:=R))
  have subs : Subsingleton R := (Nat.card_eq_one_iff_unique.mp eq).1
  have alt : (B.restrict S).IsAlt := fun x => commutation_alt D J L h da ja x.val
  apply alt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have r : ∀ y : S, B y.val x.val = 0 := fun y => alt.isRefl _ _ (hx y)
  exact congrArg Subtype.val (subs.elim (⟨x,r⟩:R) ⟨0,zero⟩)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Fields
/-! The field coordinates in Appendix A.5, including the width-three case. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {b : ℕ}

abbrev Seed (b : ℕ) (i : Block) := GaloisField 2 (bits b i + 3)
abbrev Tail (b : ℕ) (i : Block) := Space (bits b i - 3)
abbrev Seeds (b : ℕ) := ∀ i, Seed b i

theorem bits_ge (hb : 6 ≤ b) (i : Block) : 3 ≤ bits b i := by
  cases i <;> simp [bits] <;> omega

theorem seed_size (b : ℕ) (i : Block) : Nat.card (Seed b i) = 2^(bits b i+3) :=
  GaloisField.card 2 _ (by omega)

theorem sum_bits (even : Even b) : ∑ i : Block, bits b i = 5*b := by
  rw [Fintype.sum_sum_type]
  simp [bits]
  obtain ⟨k,hk⟩ := even
  omega

theorem seeds_size (even : Even b) : Nat.card (Seeds b) = 2^(5*b+24) := by
  letI : ∀ i, Fintype (Seed b i) := fun _ => Fintype.ofFinite _
  have eq (i : Block) : Fintype.card (Seed b i) = 2^(bits b i+3) := by
    rw [← Nat.card_eq_fintype_card,seed_size]
  unfold Seeds
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [eq,prod_pow_eq_pow_sum,sum_add_distrib,sum_bits even]
  simp [Block]

def hashProjection (hb : 6 ≤ b) (i : Block) :
    Seed b i ≃ₗ[K] (Tail b i × Space 6) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [GaloisField.finrank 2 (by omega),Module.finrank_prod,space_dim,space_dim]
    have := bits_ge hb i
    omega)

def compress (hb : 6 ≤ b) (i : Block) : Seed b i →+ Tail b i :=
  ((LinearMap.fst K _ _).comp (hashProjection hb i).toLinearMap).toAddMonoidHom

theorem onto (hb : 6 ≤ b) (i : Block) : Function.Surjective (compress hb i) := by
  intro y
  refine ⟨(hashProjection hb i).symm (y,0),?_⟩
  exact congrArg Prod.fst ((hashProjection hb i).apply_symm_apply (y,0))

abbrev Alphabet (b : ℕ) (i : Block) := Seed b i × Tail b i

theorem alphabet_dim (hb : 6 ≤ b) (i : Block) :
    finrank K (Dual K (Alphabet b i)) = 2 * bits b i := by
  rw [Subspace.dual_finrank_eq,Module.finrank_prod,GaloisField.finrank 2 (by omega),space_dim]
  have := bits_ge hb i
  omega

def controlsEquiv (hb : 6 ≤ b) (k : Fin 2) :
    Control b ≃ₗ[K] Dual K (Alphabet b (.inl k)) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [space_dim,alphabet_dim hb]; rfl)

def graphEquiv (hb : 6 ≤ b) (even : Even b) (j : Fin 6) :
    Space b ≃ₗ[K] Dual K (Alphabet b (.inr j)) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [space_dim,alphabet_dim hb]
    change b = 2*(b/2)
    obtain ⟨k,hk⟩ := even
    omega)

def read (hb : 6 ≤ b) (even : Even b) (i : Block) : Labels b →ₗ[K] Dual K (Alphabet b i) :=
  match i with
  | .inl k => (controlsEquiv hb k).toLinearMap.comp
      ((LinearMap.proj k).comp (LinearMap.fst K _ _))
  | .inr j => (graphEquiv hb even j).toLinearMap.comp
      ((LinearMap.proj j).comp (LinearMap.snd K _ _))

theorem read_ne (hb : 6 ≤ b) (even : Even b) (v : Labels b) (i : Block) :
    read hb even i v ≠ 0 ↔ i ∈ blocks v := by
  cases i with
  | inl k =>
    change controlsEquiv hb k (v.1 k) ≠ 0 ↔ _
    simp [blocks]
  | inr j =>
    change graphEquiv hb even j (v.2 j) ≠ 0 ↔ _
    simp [blocks]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Supports
/-!
# Grouping Pauli coefficients by their block supports

The coefficient array need not factor across uses. Only its upper
bounds on support subspaces enter this estimate.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset

theorem weighted_supports {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (n : ℕ) (support : X → Fin n → Finset I) (mass : X → ℝ)
    (positive : ∀ x, 0 ≤ mass x) (bits : I → ℕ) (nullity : Finset I → ℕ)
    (bound : ∀ t : Fin n → Finset I,
      (∑ x : X, if ∀ j, support x j ⊆ t j then mass x else 0) ≤
        ∏ j, ((∏ i ∈ t j, (2:ℝ)^bits i) * Real.sqrt (2^nullity (t j)))) :
    (∑ x : X, (∏ j, ∏ i ∈ support x j, ((2:ℝ)^(bits i+3))⁻¹) * mass x) ≤
      (∑ t : Finset I, ((8:ℝ)^t.card)⁻¹ * Real.sqrt (2^nullity t))^n := by
  classical
  let w (t : Finset I) := ∏ i ∈ t, ((2:ℝ)^(bits i+3))⁻¹
  let z (t : Finset I) := ((8:ℝ)^t.card)⁻¹ * Real.sqrt (2^nullity t)
  have wz (t : Finset I) :
      w t * ((∏ i ∈ t, (2:ℝ)^bits i) * Real.sqrt (2^nullity t)) = z t := by
    rw [← mul_assoc]
    unfold w z
    rw [← prod_mul_distrib]
    have h (i) : ((2:ℝ)^(bits i+3))⁻¹ * 2^bits i = 8⁻¹ := by
      rw [pow_add,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
      norm_num
    simp only [h,prod_const,inv_pow]
  have one (t : Fin n → Finset I) :
      (∑ x : X, if support x = t then (∏ j, w (t j)) * mass x else 0) ≤ ∏ j, z (t j) := by
    calc
      _ ≤ (∏ j, w (t j)) * ∑ x : X, if ∀ j, support x j ⊆ t j then mass x else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        by_cases he : support x = t
        · simp [he]
        · rw [if_neg he]
          apply mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
          split <;> first | exact positive _ | exact le_rfl
      _ ≤ _ := (mul_le_mul_of_nonneg_left (bound t)
        (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)).trans_eq (by
          rw [← prod_mul_distrib]
          exact prod_congr rfl fun j _ => wz _)
  have h := sum_le_sum (s:=univ) fun t _ => one t
  rw [sum_comm,← Fintype.prod_sum] at h
  simpa only [sum_ite_eq,mem_univ,if_true,prod_const,card_univ,Fintype.card_fin] using h

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Hash
/-!
# Hashing a Pauli coefficient

For a nontrivial pair of additive characters at most one seed can
give the trivial character. This gives the squared Fourier estimate
without interchanging the two expectations.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset
variable {F W : Type} [Field F] [Fintype F] [AddCommGroup W]

private theorem sign_shift (x y : ZMod 2) (hy : y ≠ 0) :
    (if x+y=0 then (1:ℝ) else -1) = -(if x=0 then 1 else -1) := by
  have hh : ∀ x y : ZMod 2, y ≠ 0 → (x+y=0 ↔ x ≠ 0) := by decide
  by_cases h : x = 0
  · simp [h,hy]
  · rw [if_pos ((hh x y hy).mpr h),if_neg h,neg_neg]

open scoped Classical in
private theorem character_mean (f : F →+ ZMod 2) :
    (∑ u, if f u = 0 then (1:ℝ) else -1) / (Fintype.card F:ℝ) =
      if ∀ u, f u = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · simp [h,Fintype.card_ne_zero]
  · push Not at h
    obtain ⟨u,hu⟩ := h
    have hsum := Equiv.sum_comp (Equiv.addRight u)
      (fun v => if f v = 0 then (1:ℝ) else -1)
    simp only [Equiv.coe_addRight,map_add,fun x => sign_shift x (f u) hu,sum_neg_distrib] at hsum
    exact div_eq_zero_iff.mpr (Or.inl (by linarith only [hsum]))

private def exponent (a : F →+ ZMod 2) (c : W →+ ZMod 2) (L : F →+ W) (h : F) :
    F →+ ZMod 2 where
  toFun u := a u + c (L (h*u))
  map_zero' := by simp
  map_add' u v := by simp only [mul_add,map_add]; abel

omit [Fintype F] in
private theorem one_seed (a : F →+ ZMod 2) (c : W →+ ZMod 2) (L : F →+ W)
    (onto : Function.Surjective L) (active : a ≠ 0 ∨ c ≠ 0) (h k : F)
    (hh : ∀ u, exponent a c L h u = 0) (hk : ∀ u, exponent a c L k u = 0) : h = k := by
  by_contra ne
  have hcz : c = 0 := by
    ext w
    obtain ⟨v,rfl⟩ := onto w
    let u := (h-k)⁻¹*v
    have hx : v = h*u-k*u := by
      rw [← sub_mul]
      exact (mul_inv_cancel_left₀ (sub_ne_zero.mpr ne) v).symm
    have he : a u + c (L (h*u)) = a u + c (L (k*u)) := (hh u).trans (hk u).symm
    rw [hx,map_sub,map_sub,add_left_cancel he,sub_self]
    rfl
  have haz : a = 0 := by
    ext u
    have he : a u + c (L (h*u)) = 0 := hh u
    simpa [hcz] using he
  exact active.elim (fun h => h haz) (fun h => h hcz)

theorem hash_bound (a : F →+ ZMod 2) (c : W →+ ZMod 2) (L : F →+ W)
    (onto : Function.Surjective L) (active : a ≠ 0 ∨ c ≠ 0) :
    (∑ h : F, ((∑ u : F, if a u + c (L (h*u)) = 0 then (1:ℝ) else -1) /
      (Fintype.card F:ℝ))^2) / Fintype.card F ≤ (Fintype.card F:ℝ)⁻¹ := by
  classical
  let P (h : F) := ∀ u, exponent a c L h u = 0
  have hcard : (univ.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro h hm k km
    exact one_seed a c L onto active h k (mem_filter.mp hm).2 (mem_filter.mp km).2
  let x (h : F) := (∑ u, if exponent a c L h u = 0 then (1:ℝ) else -1) / Fintype.card F
  have eq (h : F) : (x h)^2 = if P h then 1 else 0 := by
    unfold x P
    rw [character_mean]
    split <;> simp
  change (∑ h, (x h)^2) / (Fintype.card F:ℝ) ≤ _
  simp_rw [eq]
  rw [sum_boole,← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.CompressRank
/-!
# Counting representatives of hidden symbols

The sum over the discarded register can be invariant under a change of
the hidden string even when the individual Kraus vectors are different.
We group the entire sum before counting representative vectors.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical Matrix
variable {I F G o : Type} [Fintype I] [Fintype F] [Fintype G] [Fintype o]
  {E H : I → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (H i)]

def outer (v : o → ℂ) := Matrix.vecMulVec v (star v)

theorem count_vectors {X : Type} [Fintype X] (v : X → o → ℂ) (c : X → ℂ) :
    (∑ x, c x • outer (v x)).rank ≤ Fintype.card X := by
  let A : Matrix o X ℂ := Matrix.of fun a x => c x * v x a
  let B : Matrix X o ℂ := Matrix.of fun x b => star (v x b)
  have eq : ∑ x, c x • outer (v x) = A * B := by
    ext a b
    simp only [Matrix.sum_apply,Matrix.smul_apply,outer,Matrix.vecMulVec_apply,Pi.star_apply,
      A,B,Matrix.mul_apply,Matrix.of_apply,smul_eq_mul,mul_assoc]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem group_hidden (v : ∀ i, E i → F → G → o → ℂ)
    (key : G → ∀ i, H i) (rep : ∀ i, H i → G) (right : ∀ i y, key (rep i y) i = y)
    (same : ∀ i f u w, key u i = key w i →
      ∑ e, outer (v i e f u) = ∑ e, outer (v i e f w)) :
    (∑ k : Σ i, E i, ∑ z : F × G, outer (v k.1 k.2 z.1 z.2)).rank ≤
      ∑ i, Fintype.card (E i) * (Fintype.card F * Fintype.card (H i)) := by
  let X := Σ i, E i × F × H i
  let a (x : X) := v x.1 x.2.1 x.2.2.1 (rep x.1 x.2.2.2)
  let c (x : X) : ℂ := ∑ u : G, if key u x.1 = x.2.2.2 then 1 else 0
  have each (i : I) (f : F) :
      (∑ u, ∑ e, outer (v i e f u)) =
      ∑ y : H i, ∑ e, c ⟨i,e,f,y⟩ • outer (a ⟨i,e,f,y⟩) := by
    have eq (u : G) : ∑ e, outer (v i e f u) =
        ∑ y : H i, ∑ e, (if key u i = y then (1:ℂ) else 0) • outer (v i e f (rep i y)) := by
      rw [sum_eq_single (key u i)]
      · simpa using same i f u (rep i (key u i)) (right i _).symm
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    simp_rw [eq]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    simp only [a,c,sum_smul]
  have eq : (∑ k : Σ i, E i, ∑ z : F × G, outer (v k.1 k.2 z.1 z.2)) =
      ∑ x : X, c x • outer (a x) := by
    unfold X
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,sum_comm (f:=fun e f => ∑ y, c ⟨i,e,f,y⟩ • outer (a ⟨i,e,f,y⟩))]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm,each,sum_comm]
  rw [eq]
  exact (count_vectors a c).trans_eq (by simp [X,Fintype.card_sigma,Fintype.card_prod])

end EntanglementCost.Binary

end


