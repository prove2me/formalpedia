-- Prove2me | solution 1 for RSGPaper.QuarticSufficiency.epsilon_from_edge
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:09:12.127281+00:00
-- url     : https://prove2.me/submissions/e6dc40be-1361-45d1-b1ce-fe7f17bb4021

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_97.hex_b8.Thm_RSGPaper_QuarticAssignmentRead_reads_assignment
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

theorem dot_single (j : Fin k) (v : Cube k) : dot (indicator {j}) v = v j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ other
    simp [indicator, other]
  · simp

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem kernel_of_high_bit (a b : Position m) (high : a.2.2 = 1) :
    polar a b = 0 ↔ b = 0 ∨ b = a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change s = 1 at high
  subst s
  constructor
  · intro zero
    have vEq : y + t•v = 0 := by
      have h := congrArg Prod.fst zero
      change (1 : Bit)•y + t•v = 0 at h
      simpa only [one_smul] using h
    have uEq : x + t•u = 0 := by
      have h := congrArg (fun w : Position m => w.2.1) zero
      change (1 : Bit)•x + t•u = 0 at h
      simpa only [one_smul] using h
    have first : y = t•v := add_right_cancel (vEq.trans (QuarticCayley.double (t•v)).symm)
    have second : x = t•u := add_right_cancel (uEq.trans (QuarticCayley.double (t•u)).symm)
    have scalar : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    rcases scalar t with rfl | rfl
    · left
      simp only [zero_smul] at first second
      rw [first,second]
      rfl
    · right
      simp only [one_smul] at first second
      rw [first,second]
  · rintro (eq | eq)
    · have xy : x = 0 ∧ y = 0 ∧ t = 0 := Prod.mk.inj eq |> fun h => ⟨h.1,(Prod.mk.inj h.2).1,(Prod.mk.inj h.2).2⟩
      obtain ⟨rfl,rfl,rfl⟩ := xy
      simp [polar,dot]
    · obtain ⟨rfl,remaining⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj remaining
      simp [polar, QuarticCayley.double]

theorem clause_offset (M : Cube m →ₗ[Bit] Cube m) (u : Cube m) :
    profile M (u,0,1) = polar (u,0,1) (u+M u,0,0) := by
  change (1•(0 : Cube m)+M 0,1•u+M u,dot u 0+0) =
    (1•(0 : Cube m)+0•0,1•(u+M u)+0•u,dot u 0+dot (u+M u) 0)
  simp [dot]

theorem geometry_offset (M : Cube m →ₗ[Bit] Cube m)
    (symmetric : ∀ u v, dot u (M v) = dot v (M u)) (a : Position m) (geom : a ∈ geometry) :
    pairing a (profile M a) = 1 := by
  rcases a with ⟨u,v,w⟩
  have hi : w=1 := geom.1
  have dotOne : dot u v = 1 := geom.2
  subst w
  change dot u (1•v+M v)+dot v (1•u+M u)+1*(dot u v+0) = 1
  simp only [one_smul,one_mul,add_zero,dot_right_add,dot_swap v u,← symmetric u v]
  calc
    _ = dot u v+(dot u v+dot u v)+(dot u (M v)+dot u (M v)) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,dotOne]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

theorem explicit_row_read (a : Position m) (high : a.2.2 = 1)
    (θ : Position m →ₗ[Bit] Bit) (alternating : θ a = 0) (x : Position m) :
    explicitRow θ (polar a x) = θ x := by
  have swap : swapClear (polar a x) = x+x.2.2 • a := by
    change (a.2.2•x.1+x.2.2•a.1,a.2.2•x.2.1+x.2.2•a.2.1,(0 : Bit)) =
      (x.1+x.2.2•a.1,x.2.1+x.2.2•a.2.1,x.2.2+x.2.2*a.2.2)
    rw [high,one_smul,one_smul,mul_one,QuarticCayley.double]
  change θ (swapClear (polar a x)) = θ x
  rw [swap,map_add,map_smul,alternating,smul_zero,add_zero]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem delta_zero (a : A) (f : A → B) (origin : f 0 = 0) : delta a f 0 = f a := by
  simp [delta,origin]

theorem delta_period (a : A) (f : A → B) (x : A) : delta a f (x+a) = delta a f x := by
  rw [delta,delta,add_assoc,QuarticCayley.double,add_zero,add_comm]

theorem linear_part_alternating (a : A) (f : A → B) (ℓ : B →ₗ[Bit] Bit)
    (c : Bit) (θ : A →ₗ[Bit] Bit) (affine : ∀ x, ℓ (delta a f x) = c + θ x) : θ a = 0 := by
  have same := congrArg ℓ (delta_period a f 0)
  rw [zero_add,affine a,affine 0,map_zero] at same
  exact add_left_cancel same

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem adding (f g : A → B) (a x : A) :
    QuarticJointGuards.delta a (f+g) x = QuarticJointGuards.delta a f x + QuarticJointGuards.delta a g x := by
  simp only [QuarticJointGuards.delta,Pi.add_apply]
  abel

end RSGPaper.QuarticAffineDifference

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticStepUniqueness

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors

variable {d r : Channel → ℕ}

theorem compares_marker (j : Channel) (a : Pos (d j)) :
    comparison j a marker = (1 : Pos 1) := by
  simp [comparison,Pi.add_apply]

end RSGPaper.QuarticStepUniqueness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

theorem polar_annihilates (a b : Position m) : pairing a (polar a b) = 0 := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change dot u (s•y+t•v)+dot v (s•x+t•u)+s*(dot u y+dot x v)=0
  simp only [dot_right_add,dot_right_smul,mul_add,dot_swap v x,dot_swap v u]
  calc
    _ = (s*dot u y+s*dot u y)+(s*dot x v+s*dot x v)+(t*dot u v+t*dot u v) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem realSupport_injective : Function.Injective (@realSupport side) := by
  intro first second same
  funext g
  have present : realCoord g (first g) ∈ realSupport second := by
    rw [← same]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
  obtain ⟨h,_,eq⟩ := Finset.mem_image.mp present
  have group : h = g := congrArg dataGroup eq
  subst h
  have index := (Prod.mk.inj (Sum.inl.inj eq)).2
  apply Fin.ext
  exact (congrArg (fun i : Fin (side+1) => i.val) index).symm

theorem real_and_fixed_disjoint (slot : Slot side) (t : SliceTerm side) : realSupport slot ≠ sliceSupport t := by
  intro equal
  have present : selector (side := side) t.allocation ∈ realSupport slot := by
    rw [equal]
    simp [sliceSupport]
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  cases eq

end RSGPaper.QuarticSliceLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem real_read (weight : Slot side → Bit) (slot : Slot side) :
    realQuartic weight (realSupport slot) = weight slot := by
  classical
  unfold realQuartic
  rw [Finset.sum_eq_single slot]
  · simp
  · intro other _ distinct
    exact if_neg fun same => distinct (realSupport_injective same)
  · simp

theorem cubic_read (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (three : support.card = 3) : channelCoefficients weight support = fixedCubic side support := by
  have fixed : ∀ term : SliceTerm side, sliceSupport term ≠ support := by
    intro term equal
    rw [← equal,slice_card] at three
    omega
  have real : ∀ slot : Slot side, realSupport slot ≠ support := by
    intro slot equal
    rw [← equal,realSupport_card] at three
    omega
  rw [channelCoefficients,fixed_vanishes fixed,real_vanishes weight real,add_zero,add_zero]

theorem slot_read (weight : Slot side → Bit) (slot : Slot side) :
    channelCoefficients weight (realSupport slot) = weight slot := by
  have diff : realSupport slot ≠ polarityTags side := by
    intro equal
    have sizes := congrArg Finset.card equal
    rw [realSupport_card,polarity_card] at sizes
    omega
  rw [channelCoefficients,fixedCubic,if_neg diff,zero_add,
    fixed_vanishes (fun term => (real_and_fixed_disjoint slot term).symm),zero_add,real_read]

theorem potential_read (weight : Slot side → Bit) (support : Finset (DataIndex side)) :
    potential weight (support.map (index side).toEmbedding) = channelCoefficients weight support := by
  rw [potential,Finset.map_map]
  congr 1
  ext i
  simp



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

theorem symmetric (keep : Fin k → Bool) (u v : Cube k) :
    dot u (project keep v) = dot v (project keep u) := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_read,project_read]
  cases h : keep i <;> simp [h,mul_comm]

theorem complement_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    (x + project keep x) i = if keep i then 0 else x i := by
  have twice : ∀ b : Bit, b+b=0 := by decide
  cases h : keep i <;> simp [project_read,h,twice]

theorem geometry_with_mask (keep : Fin k → Bool) (a : QuarticDirectionSpan.Position k)
    (geom : a ∈ QuarticDirectionSpan.geometry) : pairing a (profile (project keep) a) = 1 :=
  geometry_offset (project keep) (symmetric keep) a geom

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

def b {side : ℕ} (x : Data side) : Position side := (firstInput x + mask side (firstInput x),0,0)

theorem first_offset {side : ℕ} (x : Data side) : firstProfile side (a x) = QuarticFirstPolar.polar (a x) (b x) :=
  QuarticFirstPolar.clause_offset (mask side) (firstInput x)

theorem firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (firstInput x)).1 = (splitCube (dataWidth side) (dataWidth side+3)).symm (x,0) := by
  apply (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).injective
  exact congrArg Prod.fst (firstFields x)

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

theorem data_read {side : ℕ} (x : Data side) (i : Fin (dataWidth side)) :
    firstInput x ((layout side).dataInput i) = x i := by
  have same : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [same]
  calc
    _ = (blocks (dataWidth side) (firstInput x)).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read (dataWidth side) (firstInput x) (i.castAdd (dataWidth side+3))).symm
    _ = _ := by rw [firstBlock]; simp [splitCube]

theorem complement_firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (b x).1).1 =
      (splitCube (dataWidth side) (dataWidth side+3)).symm (QuarticClauseBit.excludeGroup (group side) 0 x,0) := by
  funext i
  rw [blocks_first_read]
  change (firstInput x + QuarticMask.project (keepFirst side) (firstInput x))
    (i.castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))) = _
  rw [QuarticMask.complement_read,← blocks_first_read _ (firstInput x),firstBlock]
  refine Fin.addCases ?_ ?_ i
  · intro j
    have inside : ((j.castAdd (dataWidth side+3)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := j.isLt
    by_cases selected : group side j = 0
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
  · intro j
    have outside : ¬ ((j.natAdd (dataWidth side)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := by
      change ¬ dataWidth side + j.val < dataWidth side
      omega
    rw [keepFirst,dif_neg outside]
    simp [splitCube]

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_square (a : Cube k) (f : Cube k → Bit) : direction a (direction a f) = 0 := by
  funext x
  simp only [direction,add_assoc,QuarticCayley.double,add_zero]
  calc
    _ = (f x+f x)+(f (x+a)+f (x+a)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,Pi.zero_apply]

theorem direction_ignore (a b : Cube k) (f : Cube k → Bit) (ignores : direction a f = 0) :
    direction (b+a) f = direction b f := by
  funext x
  have vanish := congrFun ignores (x+b)
  change f ((x+b)+a)+f (x+b) = 0 at vanish
  have eq : f ((x+b)+a) = f (x+b) :=
    add_right_cancel (vanish.trans (QuarticCayley.double (f (x+b))).symm)
  simp only [direction,← add_assoc,eq]

theorem gradient_axis (c : Coefficients k) (i : Fin k) :
    coordinate (gradient c) i = direction (e i) (eval c) := by
  funext x
  exact derivative_eval i c x

/-- The triple scalar guard reads the mixed third squarefree derivative of the potential. -/
theorem triple_row (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x =
      direction (e i) (direction (e j) (direction (e l) (eval c))) x := by
  let f := eval c
  let a := e i+e j+e l
  have i_read : direction a (direction (e i) f) = direction (e j+e l) (direction (e i) f) := by
    have reorder : a = (e j+e l)+e i := by dsimp [a]; abel
    rw [reorder,direction_ignore (e i) _ _ (direction_square (e i) f)]
  have j_read : direction a (direction (e j) f) = direction (e i+e l) (direction (e j) f) := by
    have reorder : a = (e i+e l)+e j := by dsimp [a]; abel
    rw [reorder,direction_ignore (e j) _ _ (direction_square (e j) f)]
  have l_read : direction a (direction (e l) f) = direction (e i+e j) (direction (e l) f) :=
    direction_ignore _ _ _ (direction_square (e l) f)
  unfold scalar
  rw [QuarticFirstPolar.dot_left_add,QuarticFirstPolar.dot_left_add,dot_single i,dot_single j,dot_single l]
  change direction a (coordinate (gradient c) i) x + direction a (coordinate (gradient c) j) x +
    direction a (coordinate (gradient c) l) x = direction (e i) (direction (e j) (direction (e l) f)) x
  rw [gradient_axis c i,gradient_axis c j,gradient_axis c l]
  change direction a (direction (e i) f) x + direction a (direction (e j) f) x +
    direction a (direction (e l) f) x = _
  rw [i_read,j_read,l_read,direction_join,direction_join,direction_join]
  simp only [direction_commute (e j) (e i),direction_commute (e l) (e i),direction_commute (e l) (e j)]
  let ij := direction (e i) (direction (e j) f) x
  let il := direction (e i) (direction (e l) f) x
  let jl := direction (e j) (direction (e l) f) x
  let triple := direction (e i) (direction (e j) (direction (e l) f)) x
  change (ij+il+triple)+(ij+jl+triple)+(il+jl+triple)=triple
  calc
    _ = triple+(ij+ij)+(il+il)+(jl+jl)+(triple+triple) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem triple_row_eval (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = eval (tripleCoefficients c i j l) x := by
  have read (coord : Fin k) (coeff : Coefficients k) :
      eval (derivative coord coeff) = direction (e coord) (eval coeff) :=
    funext (derivative_eval coord coeff)
  rw [triple_row,tripleCoefficients,read i,read j,read l]

theorem triple_coeff_read (c : Coefficients k) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (S : Finset (Fin k)) :
    tripleCoefficients c i j l S =
      if i ∉ S ∧ j ∉ S ∧ l ∉ S then c (insert l (insert j (insert i S))) else 0 := by
  classical
  by_cases im : i ∈ S
  · simp [tripleCoefficients,derivative,im]
  · by_cases jm : j ∈ S
    · simp [tripleCoefficients,derivative,im,jm]
    · by_cases lm : l ∈ S
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij]
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij,Ne.symm il,Ne.symm jl]

theorem triple_coeff_affine (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (S : Finset (Fin k)) (large : 1 < S.card) :
    tripleCoefficients c i j l S = 0 := by
  rw [triple_coeff_read c ij il jl]
  split
  · rename_i missing
    have j_new : j ∉ insert i S := by simp [Ne.symm ij,missing.2.1]
    have l_new : l ∉ insert j (insert i S) := by simp [Ne.symm il,Ne.symm jl,missing.2.2]
    apply bound
    rw [Finset.card_insert_of_notMem l_new,Finset.card_insert_of_notMem j_new,
      Finset.card_insert_of_notMem missing.1]
    omega
  · rfl

theorem eval_affine_coeffs (c : Coefficients k) (degree : ∀ S, 1 < S.card → c S = 0) (x : Cube k) :
    eval c x = c ∅ + ∑ j : Fin k, c {j} * x j := by
  classical
  let singletons := (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k)))
  let affine := insert (∅ : Finset (Fin k)) singletons
  have excludes : (∅ : Finset (Fin k)) ∉ singletons := by
    intro member
    obtain ⟨j,_,equal⟩ := Finset.mem_image.mp member
    exact Finset.singleton_ne_empty _ equal
  have ignore (S : Finset (Fin k)) (_ : S ∈ Finset.univ) (outside : S ∉ affine) : c S * monomial S x = 0 := by
    have big : 1 < S.card := by
      by_contra h
      have shapes : S.card = 0 ∨ S.card = 1 := by omega
      rcases shapes with none | one
      · exact outside (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp none)))
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
        exact outside (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [degree S big,zero_mul]
  unfold eval
  rw [← Finset.sum_subset (Finset.subset_univ affine) ignore]
  change (∑ S ∈ insert (∅ : Finset (Fin k)) singletons, c S * monomial S x) = _
  rw [Finset.sum_insert excludes]
  change c ∅ * monomial ∅ x +
    (∑ S ∈ (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k))), c S * monomial S x) = _
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  simp [monomial]

/-- A triple guard has an explicit affine offset and one linear coefficient per complementary axis. -/
theorem triple_affine_row (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = c {l,j,i} +
      ∑ q : Fin k, tripleCoefficients c i j l {q} * x q := by
  rw [triple_row_eval,eval_affine_coeffs (tripleCoefficients c i j l) (triple_coeff_affine c bound ij il jl)]
  rw [triple_coeff_read c ij il jl]
  simp

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticTripleRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticTripleGuard
open QuarticNativeCorrection

variable {m k : ℕ}

theorem dataSlope_read (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k) (a x : Position m) :
    dataSlope P c a x = scalar (P a) (gradient c) (P x) := by
  simp only [dataSlope,dotLinear_read,QuarticJointGuards.delta,map_add,scalar,dot_right_add]

theorem dataSlope_affine (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (projection : P a = e i+e j+e l) (x : Position m) :
    dataSlope P c a x = c {l,j,i} + (linearRow c i j l).comp P x := by
  rw [dataSlope_read,projection,triple_affine_row c degree ij il jl]
  simp [linearRow,smul_eq_mul]

/-- The fixed affine part of a triple derivative can be imposed by an explicit joint row. -/
theorem explicit_constraint (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (high : a.2.2 = 1) (projection : P a = e i+e j+e l) :
    Constraint M P a (QuarticGuardRows.explicitRow ((linearRow c i j l).comp P)) (c {l,j,i}) c := by
  let θ := (linearRow c i j l).comp P
  have affine (x : Position m) : dataSlope P c a x = c {l,j,i} + θ x :=
    dataSlope_affine P c degree ij il jl a projection x
  have alternating := QuarticJointGuards.linear_part_alternating a (fun p => gradient c (P p))
    (dotLinear (P a)) (c {l,j,i}) θ affine
  let ρ := QuarticGuardRows.explicitRow θ
  have read := QuarticGuardRows.explicit_row_read a high θ alternating
  intro x
  change dataSlope P c a x + ρ (QuarticJointGuards.delta a (profile M) x) = _
  rw [affine]
  change c {l,j,i} + θ x + ρ (profile M (x+a)+profile M x) = _
  rw [canonical_difference,map_add,read]
  calc
    _ = c {l,j,i}+ρ (profile M a)+(θ x+θ x) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,ρ,θ]

end RSGPaper.QuarticTripleRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

theorem reads_a {side : ℕ} (x : Data side) : read side (a x) = x := by
  funext i
  exact data_read x i

theorem reads_b {side : ℕ} (x : Data side) :
    read side (b x) = QuarticClauseBit.excludeGroup (group side) 0 x := by
  funext i
  rw [read_at]
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) (b x).1).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by rw [complement_firstBlock]; simp [splitCube]

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

theorem channel_group_support (weight : Slot side → Bit) (S : Finset (Fin (dataWidth side)))
    (nonzero : QuarticSliceCoefficients.potential weight S ≠ 0) :
    Set.InjOn (group side) (S : Set (Fin (dataWidth side))) := by
  let T := S.map (QuarticSliceCoefficients.index side).symm.toEmbedding
  have h := (QuarticSliceCoefficients.allowed_support weight T nonzero).2
  intro i hi j hj same
  apply (QuarticSliceCoefficients.index side).symm.injective
  exact h (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩) same

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticFreeEntries

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead

variable {side : ℕ}

theorem real_index (g : Group) (i : Fin side) : IsReal (realCoord g i) := i.isLt

theorem real_support_all (slot : Slot side) (i : DataIndex side) (inside : i ∈ realSupport slot) : IsReal i := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
  exact real_index g (slot g)

theorem nonreal_independent (T : Finset (DataIndex side)) (not_all : ¬ ∀ i ∈ T, IsReal i)
    (w w' : Slot side → Bit) :
    channelCoefficients w T = channelCoefficients w' T := by
  have none : ∀ s : Slot side, realSupport s ≠ T := by
    intro s eq
    apply not_all
    intro i inside
    rw [← eq] at inside
    exact real_support_all _ i inside
  rw [channelCoefficients,channelCoefficients,real_vanishes w none,real_vanishes w' none]

theorem potential_nonreal_independent (T : Finset (Fin (dataWidth side))) (i : DataIndex side)
    (outside : ¬ IsReal i) (inside : index side i ∈ T) (w w' : Slot side → Bit) :
    potential w T = potential w' T := by
  apply nonreal_independent
  intro all
  exact outside (all i (Finset.mem_map.mpr ⟨index side i,inside,(index side).symm_apply_apply i⟩))

end RSGPaper.QuarticFreeEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticFixedRows

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticTripleRows

variable {side : ℕ}

theorem triple_high (i j l : Fin (dataWidth side)) : (triple side i j l).2.2 = 1 := by
  change (0 : Bit)+1 = 1
  exact zero_add 1

theorem triple_read (i j l : Fin (dataWidth side)) : read side (triple side i j l) = e i+e j+e l := by
  unfold triple
  rw [map_add,lift_at,show read side (0,0,1) = 0 from rfl,add_zero]

theorem canonical (i j l : Fin (dataWidth side)) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    Constraint (mask side) (read side) (triple side i j l) (row i j l)
      ((QuarticSliceCoefficients.potential 0) {l,j,i}) (QuarticSliceCoefficients.potential 0) :=
  explicit_constraint (mask side) (read side) (QuarticSliceCoefficients.potential 0) (canonical_degree 0)
    ij il jl (triple side i j l) (triple_high i j l) (triple_read i j l)

theorem canonical_constrained (weight : Slot side → Bit) :
    Constrained (QuarticSliceCoefficients.potential weight) := by
  intro i j l special ij il jl
  let I := index side i
  let J := index side j
  let L := index side l
  have IJ : I ≠ J := fun equal => ij (congrArg dataGroup ((index side).injective equal))
  have IL : I ≠ L := fun equal => il (congrArg dataGroup ((index side).injective equal))
  have JL : J ≠ L := fun equal => jl (congrArg dataGroup ((index side).injective equal))
  have same : QuarticTripleGuard.tripleCoefficients (QuarticSliceCoefficients.potential weight) I J L =
      QuarticTripleGuard.tripleCoefficients (QuarticSliceCoefficients.potential 0) I J L := by
    funext S
    rw [QuarticTripleGuard.triple_coeff_read _ IJ IL JL,QuarticTripleGuard.triple_coeff_read _ IJ IL JL]
    split
    · exact potential_nonreal_independent _ i special
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) _ _
    · rfl
  have row_eq (x : Position side) :
      dataSlope (read side) (QuarticSliceCoefficients.potential weight) (triple side I J L) x =
      dataSlope (read side) (QuarticSliceCoefficients.potential 0) (triple side I J L) x := by
    rw [dataSlope_read,dataSlope_read,triple_read,QuarticTripleGuard.triple_row_eval,
      QuarticTripleGuard.triple_row_eval,same]
  change Constraint (mask side) (read side) (triple side I J L) (row I J L)
    ((QuarticSliceCoefficients.potential 0) {L,J,I}) (QuarticSliceCoefficients.potential weight)
  intro x
  rw [row_eq]
  exact canonical I J L IJ IL JL x

end RSGPaper.QuarticFixedRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticAssignmentRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticDataTensor

variable {side : ℕ}

theorem tag_not_real (g : Group) : ¬ IsReal (tagCoord side g) := by
  change ¬ side < side
  exact Nat.lt_irrefl side

theorem polarity_not_all_real (side : ℕ) : ¬ ∀ i ∈ polarityTags side, IsReal i := by
  intro all
  have member : tagCoord side 0 ∈ polarityTags side :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩)
  exact tag_not_real 0 (all _ member)

theorem canonical_assignment (weight : Slot side → Bit) (slot : Slot side) :
    assignment (QuarticSliceCoefficients.potential weight) slot = weight slot := by
  classical
  have no_real_cubics : realCubic (QuarticSliceCoefficients.potential weight) = 0 := by
    funext S
    by_cases allowed : S.card = 3 ∧ ∀ i ∈ S, IsReal ((index side).symm i)
    · rw [realCubic,if_pos allowed]
      let T := S.map (index side).symm.toEmbedding
      have three : T.card = 3 := (Finset.card_map _).trans allowed.1
      have different : T ≠ polarityTags side := by
        intro equality
        apply polarity_not_all_real side
        intro i present
        have inside : i ∈ T := equality.symm ▸ present
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp inside
        exact allowed.2 j hj
      change channelCoefficients weight T = 0
      rw [cubic_read weight T three,fixedCubic,if_neg different]
    · exact if_neg allowed
  rw [assignment,no_real_cubics]
  have zero : eval (0 : Potential side) (QuarticLiteralDirection.literal slot false) = 0 := by simp [eval]
  rw [zero,add_zero,weightOf,potential_read,slot_read]

theorem reads_canonical (weight : Slot side → Bit) (slot : Slot side) (negative : Bool) :
    let x := QuarticLiteralDirection.literal slot negative
    scalar x (gradient (QuarticSliceCoefficients.potential weight))
      (QuarticClauseBit.excludeGroup (QuarticLiteralDirection.group side) 0 x) =
        weight slot + if negative then 1 else 0 := by
  rw [← canonical_assignment weight slot]
  exact reads_assignment _ (canonical_degree weight) (QuarticFixedRows.canonical_constrained weight)
    (QuarticCanonicalData.channel_group_support weight) slot negative

end RSGPaper.QuarticAssignmentRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1520000

namespace RSGPaper.QuarticResidualProfile

open QuarticGraphSteps (Bit)
open QuarticWitnessKernel
open QuarticDerivatives

variable {n m : ℕ} {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]

theorem data_constant (D : Lab m →ₗ[Bit] V) (Q : Lab m →ₗ[Bit] W) (f : Profile n m)
    (inside : f ∈ space D Q) (a x : Pos n) : D (delta a f x) = D (delta a f 0) := by
  have h : conditions D Q f := inside
  have at_zero := h.1 x a 0
  change D (delta a f 0+delta a f (0+x)) = 0 at at_zero
  rw [zero_add,map_add,add_comm] at at_zero
  exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticResidualProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticLocalStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticLocalProfiles
open QuarticFirstPolar
open QuarticGuardRows
open QuarticCanonicalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

structure Residual (h : Position side → Label side) : Prop where
  quadratic : ∀ a x, (Δ a h x).2 = 0
  constantData : ∀ a x, (Δ a h x).1 = (Δ a h 0).1
  orthogonal : ∀ a x, dot (QuarticProjectedData.read side a) (Δ a h x).1 = 0

def expression (w : Slot side → Bit) (ε : Bit) (b : Position side) (h : Position side → Label side) :
    Position side → Label side := ε•native w + Δ b (native w) + h

theorem delta_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (t : Bit) (f : A → B) (a x : A) :
    Δ a (t•f) x = t•Δ a f x := by
  simp only [QuarticJointGuards.delta,Pi.smul_apply,smul_add]

theorem delta_expression (w : Slot side → Bit) (ε : Bit) (a b x : Position side) (h : Position side → Label side) :
    Δ a (expression w ε b h) x =
      ε•Δ a (native w) x + Δ a (Δ b (native w)) x + Δ a h x := by
  unfold expression
  rw [QuarticAffineDifference.adding,QuarticAffineDifference.adding,delta_smul]

theorem polar_symm (a b : Position side) : polar a b = polar b a := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change (s•y+t•v,s•x+t•u,dot u y+dot x v) = (t•v+s•y,t•u+s•x,dot x v+dot u y)
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))

theorem geometry_epsilon (w : Slot side → Bit) (ε : Bit) (a b : Position side)
    (h : Position side → Label side) (residual : Residual h)
    (geometry : a ∈ QuarticDirectionSpan.geometry) (fixes : Δ a (expression w ε b h) 0 = 0) : ε = 0 := by
  have fixed := congrArg (fun y : Label side => y.2.1) fixes
  rw [delta_expression] at fixed
  change ε•Δ a (firstProfile side) 0+Δ a (Δ b (firstProfile side)) 0+(Δ a h 0).2.1 = 0 at fixed
  have vanish : (Δ a h 0).2.1 = 0 := congrArg Prod.fst (residual.quadratic a 0)
  have origin : firstProfile side 0 = 0 := QuarticNativeCorrection.profile_origin (mask side)
  rw [QuarticJointGuards.delta_zero a _ origin,first_double,vanish,
    add_zero,polar_symm b a] at fixed
  have pairing_eq := congrArg (QuarticPrimaryLayout.pairingRow a) fixed
  rw [map_add,map_smul,map_zero] at pairing_eq
  change ε*pairing a (firstProfile side a)+pairing a (polar a b)=0 at pairing_eq
  have geometry_value : pairing a (firstProfile side a) = 1 :=
    QuarticMask.geometry_with_mask (keepFirst side) a geometry
  rw [geometry_value,
    QuarticNativeCorrection.polar_annihilates,add_zero,mul_one] at pairing_eq
  exact pairing_eq

theorem commute_differences {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a b x : A) (f : A → B) : Δ a (Δ b f) x = Δ b (Δ a f) x := by
  unfold QuarticJointGuards.delta
  rw [add_assoc x a b,add_comm a b,← add_assoc x b a]
  abel

theorem same_on_clause_shift {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (a b x : A) (f : A → B) : Δ a (Δ (b+a) f) x = Δ a (Δ b f) x := by
  rw [commute_differences a (b+a),commute_differences a b]
  change Δ a f (x+(b+a))+Δ a f x = Δ a f (x+b)+Δ a f x
  rw [← add_assoc,QuarticJointGuards.delta_period a f (x+b)]

theorem reading_endpoint {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B]
    (a b : A) (f : A → B) : Δ a f 0+Δ a (Δ b f) 0 = Δ a f b := by
  rw [commute_differences a b]
  change Δ a f 0+(Δ a f (0+b)+Δ a f 0) = Δ a f b
  rw [zero_add,add_comm (Δ a f b) (Δ a f 0),QuarticCayley.cancel_twice]

theorem clause_epsilon (w : Slot side → Bit) (ε : Bit) (slot : Slot side) (negative : Bool)
    (c : Position side) (h : Position side → Label side) (residual : Residual h)
    (literal_true : w slot+(if negative then 1 else 0) = 1)
    (fixes : Δ (a (literal slot negative)) (expression w ε c h) 0 = 0) :
    ε = 0 := by
  have binary : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
  rcases binary ε with yes | no
  · exact yes
  · subst ε
    let j := literal slot negative
    let a' := a j
    let b' := b j
    have quad := congrArg (fun y : Label side => y.2.1) fixes
    rw [delta_expression,one_smul] at quad
    change Δ a' (firstProfile side) 0+Δ a' (Δ c (firstProfile side)) 0+(Δ a' h 0).2.1 = 0 at quad
    have hq : (Δ a' h 0).2.1 = 0 := congrArg Prod.fst (residual.quadratic a' 0)
    have origin : firstProfile side 0 = 0 := QuarticNativeCorrection.profile_origin (mask side)
    rw [QuarticJointGuards.delta_zero a' _ origin,
      first_double,hq,add_zero,polar_symm c a',first_offset] at quad
    have pol : polar a' (c+b') = 0 := by
      change firstPolarMap a' (c+b') = 0
      rw [map_add]
      change polar a' c+polar a' b' = 0
      exact (add_comm _ _).trans quad
    have relation : c = b' ∨ c = b'+a' := by
      rcases (kernel_of_high_bit a' (c+b') rfl).mp pol with zero | eq
      · exact Or.inl (add_right_cancel (zero.trans (QuarticCayley.double b').symm))
      · right
        calc
          _ = b'+(b'+c) := (QuarticCayley.cancel_twice b' c).symm
          _ = _ := congrArg (b'+·) ((add_comm b' c).trans eq)
    let D := QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)
    have derivative : Δ a' (Δ c D) 0 = Δ a' (Δ b' D) 0 := by
      rcases relation with eq | eq
      · rw [eq]
      · rw [eq,same_on_clause_shift]
    have data := congrArg (fun y : Label side => y.1) fixes
    rw [delta_expression,one_smul] at data
    change Δ a' D 0+Δ a' (Δ c D) 0+(Δ a' h 0).1 = 0 at data
    rw [derivative,reading_endpoint] at data
    have pairing := congrArg (dotLinear j) data
    rw [map_add,map_zero,dotLinear_read,dotLinear_read] at pairing
    have orth := residual.orthogonal a' 0
    rw [QuarticProjectedData.reads_a] at orth
    rw [orth,add_zero,QuarticCanonicalData.profile_delta,QuarticProjectedData.reads_a,QuarticProjectedData.reads_b] at pairing
    have yes : dot j (Δ j (gradient (QuarticSliceCoefficients.potential w))
        (QuarticClauseBit.excludeGroup (group side) 0 j)) = 1 :=
      (QuarticAssignmentRead.reads_canonical w slot negative).trans literal_true
    exact False.elim ((by decide : (1 : Bit) ≠ 0) (yes.symm.trans pairing))

end RSGPaper.QuarticLocalStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 1840000

noncomputable section

namespace RSGPaper.QuarticRawStabilizer

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticCanonicalResidual
open QuarticLocalStabilizer

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem raw_to_native (f : Profile (posWidth side) (labWidth side)) (a x : Pos (posWidth side)) :
    (layout side).label (delta a f x) =
      Δ ((layout side).position a) (decode f) ((layout side).position x) := by
  have h := congrFun (decode_delta a f) ((layout side).position x)
  rwa [read_decode] at h

theorem native_to_raw (f : Profile (posWidth side) (labWidth side)) (a x : Position side) :
    Δ a (decode f) x =
      (layout side).label (delta ((layout side).position.symm a) f ((layout side).position.symm x)) := by
  have h := raw_to_native f ((layout side).position.symm a) ((layout side).position.symm x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem native_residual (h : Profile (posWidth side) (labWidth side))
    (belongs : h ∈ primarySpace side) : Residual (decode h) := by
  obtain ⟨degree,score⟩ := belongs
  constructor
  · intro a x
    rw [native_to_raw]
    exact (show QuarticResidualProfile.conditions (dataOut side) (quadOut side) h from degree).2 _ _
  · intro a x
    rw [native_to_raw,native_to_raw,map_zero]
    exact QuarticResidualProfile.data_constant (dataOut side) (quadOut side) h degree _ _
  · intro a x
    rw [native_to_raw]
    have tested := score ((layout side).position.symm a) ((layout side).position.symm x)
    change dotLinear (QuarticProjectedData.read side ((layout side).position ((layout side).position.symm a)))
      ((layout side).label (delta ((layout side).position.symm a) h ((layout side).position.symm x))).1 = 0 at tested
    rw [LinearEquiv.apply_symm_apply,dotLinear_read] at tested
    exact tested

theorem decode_expression (w : Slot side → Bit) (ε : Bit) (b : Pos (posWidth side))
    (h : Profile (posWidth side) (labWidth side)) :
    decode (ε•primaryProfile w + delta b (primaryProfile w)+h) =
      expression w ε ((layout side).position b) (decode h) := by
  have base : decode (primaryProfile w) = native w := decode_encode _
  have inner := decode_delta b (primaryProfile w)
  rw [base] at inner
  funext x
  change (layout side).label
      (ε•primaryProfile w ((layout side).position.symm x) +
        delta b (primaryProfile w) ((layout side).position.symm x) + h ((layout side).position.symm x)) =
    ε•native w x+Δ ((layout side).position b) (native w) x+decode h x
  rw [map_add,map_add,map_smul]
  change ε•decode (primaryProfile w) x+decode (delta b (primaryProfile w)) x+decode h x = _
  rw [base,inner]

theorem fixes_native (f : Profile (posWidth side) (labWidth side)) (a : Pos (posWidth side))
    (zero : delta a f 0 = 0) :
    Δ ((layout side).position a) (decode f) 0 = 0 := by
  have h := raw_to_native f a 0
  rw [zero,map_zero,map_zero] at h
  exact h.symm

theorem extra_derivative (a b x : Pos 1) (h : Profile 1 1)
    (inside : h ∈ extraSpace) (ε : Bit) :
    delta a (ε•(id : Profile 1 1)+delta b (id : Profile 1 1)+h) x = ε•a := by
  have const : delta b (id : Profile 1 1) = fun _ => b := funext (extra_delta b)
  have no : delta a h x = 0 :=
    (show QuarticResidualProfile.conditions (0 : Lab 1 →ₗ[Bit] Lab 1) LinearMap.id h from inside).2 a x
  rw [map_add,map_add,map_smul,const,QuarticResidualProfile.delta_const,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,extra_delta,Pi.zero_apply,no,add_zero,add_zero]

end RSGPaper.QuarticRawStabilizer

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticRawStabilizer
open QuarticCanonicalResidual
open QuarticStepUniqueness (compares_marker guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem extra_forces_zero (w : Channel → Slot side → Bit) (ε : Bit) (f : ProfilesAt side)
    (rep : Representation w ε f) (i : Bool) (p : PositionsAt side)
    (moves : p (.inr i) = 1) (fixed : delta (p (.inr i)) (f (.inr i)) 0 = 0) : ε = 0 := by
  obtain ⟨b,h,inside,shape⟩ := rep (.inr i)
  have yes : h ∈ extraSpace := inside
  rw [shape] at fixed
  have expression : delta (p (.inr i)) (ε•(id : Profile 1 1)+delta b (id : Profile 1 1)+h) 0 = 0 := fixed
  rw [extra_derivative _ b 0 h yes ε,moves] at expression
  have coord := congrFun expression (0 : Fin 1)
  simpa only [Pi.smul_apply,Pi.one_apply,Pi.zero_apply,smul_eq_mul,mul_one] using coord

theorem epsilon_from_edge_proved (clauses : List (Clause side)) (w : Channel → Slot side → Bit)
    (sat : Satisfies clauses w) (ε : Bit) (f : ProfilesAt side) (rep : Representation w ε f)
    (p : PositionsAt side) (s : Step (fun _ => posWidth side))
    (valid : Valid (QuarticGuardTable.rules clauses) s)
    (position_eq : p = position (QuarticGuardTable.rules clauses) s)
    (fixed : ∀ i, delta (p i) (f i) 0 = 0) : ε = 0 := by
  cases s with
  | binary i =>
    apply extra_forces_zero w ε f rep i p _ (fixed (.inr i))
    rw [position_eq]
    exact binary_at i
  | comparison j a =>
    apply extra_forces_zero w ε f rep false p _ (fixed marker)
    rw [position_eq]
    exact compares_marker j a
  | guard j copy a =>
    apply extra_forces_zero w ε f rep false p _ (fixed marker)
    rw [position_eq]
    exact guards_marker _ j copy a
  | primary j copy a =>
    have belongs : (layout side).position a ∈ QuarticDirectionSpan.geometry := valid
    have peq : p (primary j copy) = a := by
      rw [position_eq]
      exact primary_at (d := fun _ => posWidth side) j copy a
    obtain ⟨b,h,inside,shape⟩ := rep (primary j copy)
    have yes : h ∈ primarySpace side := inside
    have decoded := fixes_native (f (primary j copy)) (p (primary j copy)) (fixed (primary j copy))
    have defn : f (primary j copy) = ε•primaryProfile (w j)+delta b (primaryProfile (w j))+h := shape
    rw [peq,defn,decode_expression] at decoded
    exact QuarticLocalStabilizer.geometry_epsilon (w j) ε _ _ _ (native_residual h yes) belongs decoded
  | clause v =>
    obtain ⟨c,in_clauses,equal⟩ : ∃ c ∈ clauses, v = clauseDirections c := valid
    obtain ⟨j,slot,sign,is_at,one⟩ := sat c in_clauses
    have peq : p (primary j false) = v j := by
      rw [position_eq]
      rfl
    obtain ⟨b,h,inside,shape⟩ := rep (primary j false)
    have yes : h ∈ primarySpace side := inside
    have decoded := fixes_native (f (primary j false)) (p (primary j false)) (fixed (primary j false))
    have defn : f (primary j false) = ε•primaryProfile (w j)+delta b (primaryProfile (w j))+h := shape
    rw [peq,equal,defn,decode_expression,clauseDirections,LinearEquiv.apply_symm_apply,is_at] at decoded
    exact QuarticLocalStabilizer.clause_epsilon (w j) ε slot sign _ _ (native_residual h yes) one decoded

end RSGPaper.QuarticSufficiency

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side))
  (w : RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
  RSGPaper.QuarticSufficiency.Satisfies clauses w →
    ∀ (ε : RSGPaper.QuarticGraphSteps.Bit) (f : RSGPaper.QuarticSufficiency.ProfilesAt side),
      RSGPaper.QuarticSufficiency.Representation w ε f →
        ∀ (p : RSGPaper.QuarticSufficiency.PositionsAt side)
          (s :
            RSGPaper.QuarticGraphColors.Step fun (x : RSGPaper.QuarticGraphSteps.Channel) =>
              RSGPaper.QuarticCanonicalProfiles.posWidth side),
          RSGPaper.QuarticGraphColors.Valid (RSGPaper.QuarticGuardTable.rules clauses) s →
            p = RSGPaper.QuarticGraphColors.position (RSGPaper.QuarticGuardTable.rules clauses) s →
              (∀ (i : RSGPaper.QuarticGraphSteps.Factor), (RSGPaper.delta (p i)) (f i) 0 = 0) → ε = 0 := by
  exact RSGPaper.QuarticSufficiency.epsilon_from_edge_proved
#print axioms solution
