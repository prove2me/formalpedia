-- Prove2me | Definitions.hex_fa.hex_1f.Def_DSubmissionAdaptiveNativeAdaptiveProductChart
-- name    : DSubmissionAdaptiveNativeAdaptiveProductChart
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:45:57.397879+00:00
-- url     : https://prove2.me/theorems/fa1fb9ed-ba11-54e4-8f25-eec37048c656
-- title:
--   D module Submission.AdaptiveNative.AdaptiveProductChart
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_53.hex_67.Def_DSubmissionAdaptiveNativeAdaptiveLabelFrames
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The explicit star-anchored chart of a proper product of letter sets

The local representative uses one bit per physical letter. Its middle bits
are the stored block, its zero-letter bit is the block parity, and its
last-letter bit starts at zero. Flipping every bit when the omitted bit is
one gives the unique even representative vanishing at that letter. -/

namespace AdaptiveDFT.AdaptiveProductChart

open AdaptiveDFT.AdaptiveLabelFrames Finset
open scoped BigOperators
noncomputable section

variable {a L : ℕ}

abbrev Block (a : ℕ) := Fin a → Bit
abbrev Mask (a : ℕ) := Letter a → Bit

def rawMask (z : Block a) : Mask a
  | none => ∑ u, z u
  | some none => 0
  | some (some u) => z u

def omitMask (o : Letter a) (z : Block a) : Mask a := fun j => rawMask z j + rawMask z o
def block (m : Mask a) : Block a := fun u => m (some (some u)) + m (some none)

theorem sum_letter (m : Mask a) :
    ∑ j, m j = m none + (m (some none) + ∑ u, m (some (some u))) := by
  rw [Fintype.sum_option,Fintype.sum_option]

theorem cancel (x : Bit) : x+x=0 := CharTwo.add_self_eq_zero x

theorem xor_three (x y : Bit) : x+y+y=x := by rw [add_assoc,cancel,add_zero]

theorem omit_zero (o : Letter a) (z : Block a) : omitMask o z o = 0 := cancel _

theorem omit_even (ha : Even a) (o : Letter a) (z : Block a) : ∑ j, omitMask o z j = 0 := by
  have hc : (a : Bit)=0 := ZMod.natCast_eq_zero_iff_even.mpr ha
  rw [sum_letter]
  simp [omitMask,rawMask,sum_add_distrib,hc, add_comm, add_left_comm, cancel]

theorem block_omit (o : Letter a) (z : Block a) : block (omitMask o z) = z := by
  funext u
  simp [block,omitMask,rawMask,xor_three]

theorem omit_block (ha : Even a) (o : Letter a) (m : Mask a) (he : ∑ j, m j = 0) (ho : m o=0) :
    omitMask o (block m) = m := by
  have hc : (a : Bit)=0 := ZMod.natCast_eq_zero_iff_even.mpr ha
  rw [sum_letter] at he
  have hz : ∑ u, m (some (some u)) = m none + m (some none) := by
    calc _ = (m none + m (some none)) + (m none + (m (some none) + ∑ u, m (some (some u)))) := by
                simp [← add_assoc, add_comm, cancel]
         _ = _ := by rw [he,add_zero]
  have hr (j : Letter a) : rawMask (block m) j = m j + m (some none) := by
    rcases j with _ | (_ | u) <;> simp [rawMask,block,sum_add_distrib,hc,hz,cancel]
  funext j
  simp [omitMask,hr,ho,xor_three]

abbrev StarIndex (anchor omitted : Letter a) := {j : Letter a // j ≠ anchor ∧ j ≠ omitted}

def extend (A o : Letter a) (c : StarIndex A o → Bit) (j : Letter a) :=
  if h : j≠A ∧ j≠o then c ⟨j,h⟩ else 0

/-- The star coefficients at every letter except the anchor and the omitted
letter determine the anchor bit by the even parity equation. -/
def starMask (A o : Letter a) (c : StarIndex A o → Bit) : Mask a :=
  fun j => extend A o c j + if j=A then ∑ t, extend A o c t else 0

theorem star_even (A o : Letter a) (c : StarIndex A o → Bit) : ∑ j, starMask A o c j = 0 := by
  simp [starMask,sum_add_distrib,cancel]
theorem star_omit (A o : Letter a) (h : A≠o) (c : StarIndex A o → Bit) : starMask A o c o = 0 := by
  simp [starMask,extend,Ne.symm h]
theorem star_entry (A o : Letter a) (c : StarIndex A o → Bit) (j : StarIndex A o) :
    starMask A o c j.val = c j := by simp [starMask,extend,j.property]

theorem even_ext (A : Letter a) (x y : Mask a) (hx : ∑ j,x j=0) (hy : ∑ j,y j=0)
    (h : ∀ j, j≠A → x j=y j) : x=y := by
  have ho : ∑ j ∈ univ.erase A,x j = ∑ j ∈ univ.erase A,y j :=
    sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
  have hA : x A = y A := by
    rw [← sum_erase_add _ _ (mem_univ A),ho] at hx
    rw [← sum_erase_add _ _ (mem_univ A)] at hy
    exact add_left_cancel (hx.trans hy.symm)
  funext j
  by_cases hj : j=A
  · simpa [hj] using hA
  · exact h j hj

def readStar (A o : Letter a) (z : Block a) (j : StarIndex A o) := omitMask o z j.val
def makeStar (A o : Letter a) (c : StarIndex A o → Bit) := block (starMask A o c)

theorem read_make (ha : Even a) (A o : Letter a) (h : A≠o) (c : StarIndex A o → Bit) :
    readStar A o (makeStar A o c) = c := by
  funext j
  simp [readStar,makeStar,omit_block ha o _ (star_even A o c) (star_omit A o h c),star_entry]

theorem make_read (ha : Even a) (A o : Letter a) (h : A≠o) (z : Block a) :
    makeStar A o (readStar A o z) = z := by
  have he : starMask A o (readStar A o z) = omitMask o z := by
    apply even_ext A _ _ (star_even ..) (omit_even ha o z)
    intro j hj
    by_cases hjo : j=o
    · subst j
      rw [star_omit _ _ h, omit_zero]
    · exact star_entry _ _ _ ⟨j,hj,hjo⟩
  rw [makeStar,he,block_omit]

def delta {ι : Type*} [DecidableEq ι] (j : ι) (k : ι) : Bit := if k=j then 1 else 0

theorem block_delta (j : Letter a) : block (delta j) = letterBit j := by
  funext u
  rcases j with _|(_|v) <;> simp [block,delta,letterBit,eq_comm]

theorem star_delta (A o : Letter a) (v : StarIndex A o) :
    starMask A o (delta v) = delta v.val + delta A := by
  have he (j : Letter a) : extend A o (delta v) j = delta v.val j := by
    by_cases h : j≠A ∧ j≠o
    · simp [extend,h,delta,Subtype.ext_iff]
    · have hn : j≠v.val := by rintro rfl; exact h v.property
      simp [extend,h,delta,hn]
  funext j
  simp [starMask,he,delta]

theorem make_delta (A o : Letter a) (v : StarIndex A o) :
    makeStar A o (delta v) = letterBit v.val + letterBit A := by
  rw [makeStar,star_delta,← block_delta v.val,← block_delta A]
  funext j
  simp [block]; abel

/-! ## The full canonical chart -/

abbrev Anchors (L a : ℕ) := Fin L → Letter a
abbrev LocalTag (A o : Anchors L a) := (i : Fin L) × StarIndex (A i) (o i)
abbrev Tag (A o : Anchors L a) := Option (Option (LocalTag A o))
abbrev Coeff (A o : Anchors L a) := Tag A o → Bit
abbrev Ambient (L a : ℕ) := AdaptiveLabelFrames.Vector (Tail L a)

def part (A o : Anchors L a) (c : Coeff A o) (i : Fin L) (j : StarIndex (A i) (o i)) : Bit :=
  c (some (some ⟨i,j⟩))
def common (A o : Anchors L a) (c : (i : Fin L) → StarIndex (A i) (o i) → Bit) :=
  ∑ i, ∑ j, c i j * (nonzeroBit (A i) + nonzeroBit j.val)
def bareBlock (A : Anchors L a) (x : Ambient L a) (i : Fin L) (u : Fin a) :=
  x (some (some (i,u))) + x none * letterBit (A i) u

def vector (A o : Anchors L a) (c : Coeff A o) : Ambient L a
  | none => c none
  | some none => c (some none) + (c none * (label A (some none)) + common A o (part A o c))
  | some (some (i,u)) => makeStar (A i) (o i) (part A o c i) u + c none * letterBit (A i) u

def coordinates (A o : Anchors L a) (x : Ambient L a) : Coeff A o :=
  let stars := fun i => readStar (A i) (o i) (bareBlock A x i)
  fun tag => match tag with
    | none => x none
    | some none => x (some none) + (x none * label A (some none) + common A o stars)
    | some (some ⟨i,j⟩) => stars i j

theorem part_coords (A o : Anchors L a) (x : Ambient L a) :
    part A o (coordinates A o x) = fun i => readStar (A i) (o i) (bareBlock A x i) := rfl

theorem bare_vector (A o : Anchors L a) (c : Coeff A o) (i : Fin L) :
    bareBlock A (vector A o c) i = makeStar (A i) (o i) (part A o c i) := by
  funext u
  exact xor_three _ _

theorem coordinates_vector (ha : Even a) (A o : Anchors L a) (ho : ∀ i, A i≠o i) (c : Coeff A o) :
    coordinates A o (vector A o c) = c := by
  funext tag
  rcases tag with _|(_|⟨i,j⟩)
  · rfl
  · simp [coordinates, bare_vector, read_make ha _ _ (ho _), vector,part,xor_three]
  · simp [coordinates, bare_vector, read_make ha _ _ (ho _),part]

theorem vector_coordinates (ha : Even a) (A o : Anchors L a) (ho : ∀ i, A i≠o i) (x : Ambient L a) :
    vector A o (coordinates A o x) = x := by
  funext k
  rcases k with _|(_|⟨i,u⟩)
  · rfl
  · exact xor_three _ _
  · change makeStar (A i) (o i) (readStar (A i) (o i) (bareBlock A x i)) u + x none*letterBit (A i) u = _
    rw [make_read ha _ _ (ho i)]
    exact xor_three _ _

theorem raw_add (x y : Block a) : rawMask (x+y)=rawMask x+rawMask y := by
  funext j
  rcases j with _|(_|u) <;> simp [rawMask,sum_add_distrib]
theorem read_add (A o : Letter a) (x y : Block a) :
    readStar A o (x+y)=readStar A o x+readStar A o y := by
  funext j
  simp [readStar,omitMask,raw_add]
  abel
theorem common_add (A o : Anchors L a)
    (v w : (i : Fin L) → StarIndex (A i) (o i) → Bit) :
    common A o (v+w) = common A o v + common A o w := by
  simp [common,add_mul,sum_add_distrib]
theorem bare_add (A : Anchors L a) (x y : Ambient L a) (i : Fin L) :
    bareBlock A (x+y) i = bareBlock A x i + bareBlock A y i := by
  funext u
  simp [bareBlock,add_mul]; abel

theorem coords_add (A o : Anchors L a) (x y : Ambient L a) :
    coordinates A o (x+y)=coordinates A o x+coordinates A o y := by
  have hc : (fun i => readStar (A i) (o i) (bareBlock A (x+y) i)) =
      (fun i => readStar (A i) (o i) (bareBlock A x i)) + (fun i => readStar (A i) (o i) (bareBlock A y i)) := by
    funext i; rw [bare_add,read_add]; rfl
  funext tag
  rcases tag with _|(_|⟨i,j⟩)
  · rfl
  · simp only [coordinates,hc,common_add,Pi.add_apply,add_mul]; abel
  · simp [coordinates,bare_add,read_add]

/-- This linear equivalence reads numerical block coordinates and synthesizes
the physical basis vectors. It includes the empty-block alphabet q=2. -/
def chart (ha : Even a) (A o : Anchors L a) (ho : ∀ i,A i≠o i) :
    Ambient L a ≃ₗ[Bit] Coeff A o where
  toFun := coordinates A o
  invFun := vector A o
  left_inv := vector_coordinates ha A o ho
  right_inv := coordinates_vector ha A o ho
  map_add' := coords_add A o
  map_smul' t x := by
    have hz : coordinates A o 0 = 0 := by
      have hh := coords_add A o 0 0
      rw [add_zero] at hh
      exact (add_eq_left.mp hh.symm)
    have hc : ∀ t : Bit,t=0 ∨ t=1 := by decide
    rcases hc t with rfl|rfl <;> simp [hz]

theorem make_zero (A o : Letter a) : makeStar A o 0 = 0 := by
  have he (j : Letter a) : extend A o 0 j = 0 := by simp [extend]
  funext u
  simp [makeStar,block,starMask,he]

theorem part_base (A o : Anchors L a) : part A o (delta none) = 0 := by
  funext i j; simp [part,delta]
theorem part_second (A o : Anchors L a) : part A o (delta (some none)) = 0 := by
  funext i j; simp [part,delta]

theorem common_zero (A o : Anchors L a) : common A o 0 = 0 := by simp [common]

theorem vector_base (A o : Anchors L a) : vector A o (delta none) = label A := by
  funext j
  rcases j with _|(_|⟨i,u⟩) <;> simp [vector,part_base,delta,common_zero,make_zero,label]
theorem vector_second (A o : Anchors L a) : vector A o (delta (some none)) = unit (some none) := by
  funext j
  rcases j with _|(_|⟨i,u⟩) <;> simp [vector,part_second,delta,common_zero,make_zero,unit]

theorem part_self (A o : Anchors L a) (i : Fin L) (j : StarIndex (A i) (o i)) :
    part A o (delta (some (some ⟨i,j⟩))) i = delta j := by
  funext t
  simp [part,delta]
theorem part_other (A o : Anchors L a) (i : Fin L) (j : StarIndex (A i) (o i))
    (k : Fin L) (hk : k≠i) : part A o (delta (some (some ⟨i,j⟩))) k = 0 := by
  funext t
  have hn : (⟨k,t⟩ : LocalTag A o) ≠ ⟨i,j⟩ := fun h => hk (congrArg Sigma.fst h)
  simp [part,delta,hn]

theorem vector_star (A o : Anchors L a) (i : Fin L) (v : StarIndex (A i) (o i)) :
    vector A o (delta (some (some ⟨i,v⟩))) = label (Function.update A i v.val) - label A := by
  rw [label_update_sub]
  have hcom : common A o (part A o (delta (some (some ⟨i,v⟩)))) = nonzeroBit (A i)+nonzeroBit v.val := by
    unfold common
    rw [Fintype.sum_eq_single i (fun k hk => by rw [part_other _ _ _ _ _ hk]; simp)]
    simp [part_self,delta,ite_mul]
  have hneg (u v : Bit) : u-v=u+v := by rw [sub_eq_add_neg,CharTwo.neg_eq]
  funext k
  rcases k with _|(_|⟨j,u⟩)
  · simp [vector,delta,contribution]
  · simp [vector,hcom,delta,contribution,hneg,add_comm]
  · by_cases hj : j=i
    · subst j
      simp [vector,part_self,make_delta,delta,contribution,hneg]
    · simp [vector,part_other _ _ _ _ _ hj,make_zero,delta,contribution,Ne.symm hj]

/-! ## The allowed-product prefix -/

abbrev ProductSets (L a : ℕ) := Fin L → Finset (Letter a)
abbrev FrontIndex (S : ProductSets L a) (A : Anchors L a) :=
  Option ((i : Fin L) × ↥((S i).erase (A i)))

def frontTag (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i ∉ S i) :
    FrontIndex S A → Tag A o
  | none => none
  | some ⟨i,j⟩ => some (some ⟨i,⟨j.val,(mem_erase.mp j.property).1,
      fun he => ho i (he ▸ (mem_erase.mp j.property).2)⟩⟩)

theorem front_injective (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i ∉ S i) :
    Function.Injective (frontTag S A o ho) := by
  intro x y he
  rcases x with _|⟨i,⟨j,h⟩⟩ <;> rcases y with _|⟨k,⟨l,g⟩⟩ <;> simp [frontTag] at he ⊢
  obtain ⟨rfl,hh⟩ := he
  simp_all

def physicalColumn (A o : Anchors L a) (t : Tag A o) := vector A o (delta t)

def targetSpan (S : ProductSets L a) :=
  Submodule.span Bit {x : Ambient L a | ∃ v : Anchors L a, (∀ i, v i ∈ S i) ∧ label v=x}

/-- The front column set spans precisely the full Cartesian target directions. -/
theorem target_span (S : ProductSets L a) (A o : Anchors L a) (hA : ∀ i,A i ∈ S i) (ho : ∀ i,o i ∉ S i) :
    targetSpan S = Submodule.span Bit (Set.range fun t => physicalColumn A o (frontTag S A o ho t)) := by
  let P := Submodule.span Bit (Set.range fun t => physicalColumn A o (frontTag S A o ho t))
  have hcol (t : FrontIndex S A) : physicalColumn A o (frontTag S A o ho t) ∈ P :=
    Submodule.subset_span ⟨t,rfl⟩
  have hlabel (v : Anchors L a) (h : ∀ i,v i∈S i) : label v ∈ targetSpan S :=
    Submodule.subset_span ⟨v,h,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨v,hv,rfl⟩
    apply rectangle_span (fun i => ↑(S i)) A P
    · simpa [physicalColumn,frontTag,vector_base] using hcol none
    · intro i j hj hn
      let t : FrontIndex S A := some ⟨i,⟨j,mem_erase.mpr ⟨hn,hj⟩⟩⟩
      simpa [t,physicalColumn,frontTag,vector_star] using hcol t
    · exact hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    rcases t with _|⟨i,j⟩
    · simpa [physicalColumn,frontTag,vector_base] using hlabel A hA
    · simp only [frontTag,physicalColumn,vector_star]
      refine (targetSpan S).sub_mem (hlabel _ ?_) (hlabel A hA)
      intro k
      by_cases h : k=i
      · subst k; simpa using (mem_erase.mp j.property).2
      · simpa [h] using hA k

def prefixWidth (S : ProductSets L a) := 1 + ∑ i, ((S i).card-1)

theorem front_card (S : ProductSets L a) (A : Anchors L a) (hA : ∀ i,A i∈S i) :
    Fintype.card (FrontIndex S A) = prefixWidth S := by
  simp only [FrontIndex,Fintype.card_option,Fintype.card_sigma,Fintype.card_coe,prefixWidth]
  rw [Nat.add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  exact card_erase_of_mem (hA i)

theorem target_rank (ha : Even a) (S : ProductSets L a) (A o : Anchors L a)
    (hA : ∀ i,A i∈S i) (ho : ∀ i,o i∉S i) :
    Module.finrank Bit (targetSpan S) = prefixWidth S := by
  classical
  have hn (i : Fin L) : A i≠o i := fun h => ho i (h ▸ hA i)
  let B := (Pi.basisFun Bit (Tag A o)).map (chart ha A o hn).symm
  have he (t : Tag A o) : B t = physicalColumn A o t := by
    change (chart ha A o hn).symm ((Pi.basisFun Bit (Tag A o)) t) = vector A o (delta t)
    rw [Pi.basisFun_apply]
    change vector A o (Pi.single t 1) = vector A o (delta t)
    apply congrArg (vector A o)
    funext j
    by_cases hj : j=t <;> simp [delta,hj]
  have hl : LinearIndependent Bit (fun t => physicalColumn A o (frontTag S A o ho t)) := by
    have hb := B.linearIndependent.comp _ (front_injective S A o ho)
    change LinearIndependent Bit (fun t => B (frontTag S A o ho t)) at hb
    simpa only [he] using hb
  rw [target_span S A o hA ho,finrank_span_eq_card hl, front_card S A hA]

/-- Half-alphabet factors on D and singletons elsewhere give the physical
prefix size 1+|D|(q/2-1), with q=a+2. -/
theorem coset_prefixWidth (S : ProductSets L a) (D : Finset (Fin L))
    (h : ∀ i, (S i).card = if i∈D then (a+2)/2 else 1) :
    prefixWidth S = 1+D.card*((a+2)/2-1) := by
  unfold prefixWidth
  congr 1
  calc
    _ = ∑ i : Fin L, if i∈D then (a+2)/2-1 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i∈D <;> simp [h,hi]
    _ = _ := by simp

/-! ## Numeric prefix slots -/

abbrev FrontStar (S : ProductSets L a) (A : Anchors L a) := (i : Fin L) × ↥((S i).erase (A i))
abbrev BackStar (S : ProductSets L a) (A o : Anchors L a) :=
  (i : Fin L) × {j : StarIndex (A i) (o i) // j.val ∉ S i}

def backTag (S : ProductSets L a) (A o : Anchors L a) :
    Option (BackStar S A o) → Tag A o
  | none => some none
  | some ⟨i,j⟩ => some (some ⟨i,j.val⟩)

def splitTags (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i∉S i) :
    (FrontIndex S A ⊕ Option (BackStar S A o)) ≃ Tag A o where
  toFun := Sum.elim (frontTag S A o ho) (backTag S A o)
  invFun
    | none => .inl none
    | some none => .inr none
    | some (some ⟨i,j⟩) => if h : j.val ∈ S i then .inl (some ⟨i,⟨j.val,mem_erase.mpr ⟨j.property.1,h⟩⟩⟩)
      else .inr (some ⟨i,⟨j,h⟩⟩)
  left_inv t := by
    rcases t with (_|⟨i,j⟩)|(_|⟨i,j⟩) <;> try rfl
    · simp [frontTag,(mem_erase.mp j.property).2]
    · simp [backTag,j.property]
  right_inv t := by
    rcases t with _|(_|⟨i,j⟩) <;> try rfl
    by_cases h : j.val∈S i <;> simp [h,frontTag,backTag]

/-- The supplied enumerations fix the order within each star block. The
first slot is the base, and the first slot after the front is the second unit. -/
def numbered {n m : ℕ} (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i∉S i)
    (inside : Fin n ≃ FrontStar S A) (outside : Fin m ≃ BackStar S A o) :
    Fin ((n+1)+(m+1)) ≃ Tag A o :=
  finSumFinEquiv.symm.trans ((((finSuccEquiv n).trans inside.optionCongr).sumCongr
    ((finSuccEquiv m).trans outside.optionCongr)).trans (splitTags S A o ho))

theorem numbered_front {n m : ℕ} (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i∉S i)
    (inside : Fin n ≃ FrontStar S A) (outside : Fin m ≃ BackStar S A o) (i : Fin (n+1)) :
    numbered S A o ho inside outside (i.castAdd (m+1)) =
      frontTag S A o ho (((finSuccEquiv n).trans inside.optionCongr) i) := by
  simp [numbered,splitTags]

theorem numbered_second {n m : ℕ} (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i∉S i)
    (inside : Fin n ≃ FrontStar S A) (outside : Fin m ≃ BackStar S A o) :
    numbered S A o ho inside outside (Fin.natAdd (n+1) 0) = some none := by
  simp [numbered,splitTags,backTag]

theorem numbered_base {n m : ℕ} (S : ProductSets L a) (A o : Anchors L a) (ho : ∀ i,o i∉S i)
    (inside : Fin n ≃ FrontStar S A) (outside : Fin m ≃ BackStar S A o) :
    numbered S A o ho inside outside ((0 : Fin (n+1)).castAdd (m+1)) = none := by
  simp [numbered_front,frontTag]

theorem numbered_width {n : ℕ} (S : ProductSets L a) (A : Anchors L a) (hA : ∀ i,A i∈S i)
    (inside : Fin n ≃ FrontStar S A) : n+1 = prefixWidth S := by
  have hc := Fintype.card_congr inside
  rw [← front_card S A hA]
  simpa only [FrontIndex,FrontStar,Fintype.card_option,Fintype.card_fin] using congrArg (· + 1) hc

/-- Exactly the initial contiguous numeric slots give the target span. -/
theorem numbered_span {n m : ℕ} (S : ProductSets L a) (A o : Anchors L a)
    (hA : ∀ i,A i∈S i) (ho : ∀ i,o i∉S i) (inside : Fin n ≃ FrontStar S A) (outside : Fin m ≃ BackStar S A o) :
    Submodule.span Bit (Set.range fun i : Fin (n+1) =>
      physicalColumn A o (numbered S A o ho inside outside (i.castAdd (m+1)))) = targetSpan S := by
  rw [target_span S A o hA ho]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,congrArg (physicalColumn A o) (numbered_front S A o ho inside outside i).symm⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨i,rfl⟩ := ((finSuccEquiv n).trans inside.optionCongr).surjective t
    exact ⟨i,congrArg (physicalColumn A o) (numbered_front S A o ho inside outside i)⟩

theorem dimension (ha : Even a) (A o : Anchors L a) (ho : ∀ i,A i≠o i) :
    Fintype.card (Tag A o) = 2+L*a := by
  have he := (chart ha A o ho).finrank_eq
  simp only [Ambient,Coeff,AdaptiveLabelFrames.Vector,Module.finrank_pi] at he
  exact he.symm.trans AdaptiveLabelFrames.dimension

end
end AdaptiveDFT.AdaptiveProductChart


