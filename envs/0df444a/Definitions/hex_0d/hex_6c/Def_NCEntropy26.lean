-- Prove2me | Definitions.hex_0d.hex_6c.Def_NCEntropy26
-- name    : NCEntropy26
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:59:54.890605+00:00
-- url     : https://prove2.me/theorems/0d6cf934-65d3-5c7c-b50c-e483542511d5
-- title:
--   The cost of broken cycles and the Bell entropy bound
-- statement:
--   Short connected components contribute a finite sum over rooted walks of at most three arrows. Each remaining component contains a run of four distinct arrows, so the mean remainder is bounded by counting the required independent nominations. Comparing the lifted walks with the identity matching penalizes broken cycles and yields the comparison estimate for Bell inputs with zero defects.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.RootTriple, Noncomputability.RootedValue, Noncomputability.RootLift, Noncomputability.ShortDefect.

import Definitions.hex_5f.hex_dd.Def_NCEntropy25

/- Noncomputability.RootTriple -/
section
/-! # Counting three-arrow components by their possible roots -/

/-! ## Three-arrow walks and their underlying edge sets -/

namespace Noncomputability.Sampling.Pivot.RootTriple
open Finset
open scoped Classical

abbrev Quad (k : ℕ) := Fin k × Fin k × Fin k × Fin k

variable {k : ℕ} {π : Equiv.Perm (Fin k)} {G C : Edges k}

def viable (π : Equiv.Perm (Fin k)) (G : Edges k) (q : Quad k) : Prop :=
  link π G q.1 q.2.1 ∧ link π G q.2.1 q.2.2.1 ∧ link π G q.2.2.1 q.2.2.2 ∧
    q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2

def arrows (π : Equiv.Perm (Fin k)) (q : Quad k) : Edges k :=
  {(q.1, π q.2.1), (q.2.1, π q.2.2.1), (q.2.2.1, π q.2.2.2)}

theorem distinct (noLoop : ∀ i, ¬ link π G i i) {a b c d : Fin k}
    (h : viable π G (a,b,c,d)) : a ≠ b ∧ b ≠ c ∧ c ≠ d := by
  obtain ⟨hab,hbc,hcd,_,_⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact noLoop _ hab
  · rintro rfl
    exact noLoop _ hbc
  · rintro rfl
    exact noLoop _ hcd

/-- Every arrow meets the middle one, so a subset with no boundary
is either empty or contains all three arrows. -/
private theorem connected (π : Equiv.Perm (Fin k)) (a b c d : Fin k) :
    Connected π (arrows π (a,b,c,d)) := by
  have meet (e) (he : e ∈ arrows π (a,b,c,d)) :
      ∃ i ∈ ends π e, i ∈ ends π (b,π c) := by
    simp only [arrows, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨b, by simp [ends], by simp [ends]⟩
    · exact ⟨b, by simp [ends], by simp [ends]⟩
    · exact ⟨c, by simp [ends], by simp [ends]⟩
  intro A sub ne proper
  by_contra no
  obtain ⟨e,he⟩ := ne
  obtain ⟨i,hi,hm⟩ := meet e (sub he)
  have mid : (b,π c) ∈ A := by
    by_contra absent
    exact no ⟨_,mem_sdiff.mpr ⟨by simp [arrows],absent⟩,i,hm,mem_biUnion.mpr ⟨e,he,hi⟩⟩
  apply proper
  refine Subset.antisymm sub ?_
  intro f hf
  obtain ⟨j,hj,hm'⟩ := meet f hf
  by_contra absent
  exact no ⟨f,mem_sdiff.mpr ⟨hf,absent⟩,j,hj,mem_biUnion.mpr ⟨_,mid,hm'⟩⟩

theorem into (noLoop : ∀ i, ¬ link π G i i) {q : Quad k} (h : viable π G q) :
    arrows π q ∈ (shortSets π G).filter (fun C => C.card = 3) := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨ab,bc,cd⟩ := distinct noLoop h
  unfold viable at h
  obtain ⟨l₁,l₂,l₃,ac,bd⟩ := h
  change a ≠ c at ac
  change b ≠ d at bd
  have size : (arrows π (a,b,c,d)).card = 3 := by
    unfold arrows
    rw [card_insert_of_notMem (by simp [ab,ac]), card_insert_of_notMem (by simp [bc])]
    simp
  have sub : arrows π (a,b,c,d) ⊆ G := by
    intro e he
    simp only [arrows, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact l₁
    · exact l₂
    · exact l₃
  have simple : Simple (arrows π (a,b,c,d)) := by
    constructor <;> intro e he f hf eq <;>
      simp only [arrows, mem_insert, mem_singleton] at he hf <;>
      rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
      first | rfl | simp [ab,bc,cd,ac,bd,ab.symm,bc.symm,cd.symm,ac.symm,bd.symm] at eq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,
    card_pos.mp (by omega), connected π a b c d, size.le, simple⟩, size⟩

/-- A traversal gives a root of every three-arrow edge set. -/
theorem represents (noLoop : ∀ i, ¬ link π G i i)
    (h : C ∈ (shortSets π G).filter (fun C => C.card = 3)) :
    ∃ q, viable π G q ∧ arrows π q = C := by
  obtain ⟨short,size⟩ := mem_filter.mp h
  obtain ⟨sub,ne,conn,_,sc⟩ := mem_filter.mp short
  have inG := mem_powerset.mp sub
  obtain ⟨L⟩ := trace_exists sc conn ne
  let i : Fin C.card := ⟨0, by omega⟩
  let j : Fin C.card := ⟨1, by omega⟩
  let l : Fin C.card := ⟨2, by omega⟩
  let d := π.symm (L.dst l)
  have edge (r : Fin C.card) : (L.src r,L.dst r) ∈ C := (L.order r).property
  have e₁ : (L.src i,π (L.src j)) ∈ C := by
    rw [← show L.dst i = π (L.src j) from L.step i j rfl]
    exact edge i
  have e₂ : (L.src j,π (L.src l)) ∈ C := by
    rw [← show L.dst j = π (L.src l) from L.step j l rfl]
    exact edge j
  have e₃ : (L.src l,π d) ∈ C := by simpa [d] using edge l
  have diff : L.src j ≠ d := by
    intro eq
    have same : L.dst i = L.dst l :=
      (show L.dst i = π (L.src j) from L.step i j rfl).trans
        (π.apply_eq_iff_eq_symm_apply.mpr eq)
    exact Nat.zero_ne_add_one 1 (congrArg Fin.val (L.dst_inj sc same))
  let q : Quad k := (L.src i,L.src j,L.src l,d)
  have good : viable π G q :=
    ⟨inG e₁,inG e₂,inG e₃, fun eq => Nat.zero_ne_add_one 1
      (congrArg Fin.val (L.src_inj sc eq)),diff⟩
  refine ⟨q,good,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    simp only [q,arrows,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact e₁
    · exact e₂
    · exact e₃
  · exact (size.trans (mem_filter.mp (into noLoop good)).2.symm).le

end Noncomputability.Sampling.Pivot.RootTriple

/-! ## The possible roots of a three-arrow walk -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.RootTriple
open Finset
open scoped Classical

variable {k : ℕ} {π : Equiv.Perm (Fin k)} {G : Edges k} {a b c d : Fin k}

def roots (π : Equiv.Perm (Fin k)) (G : Edges k) := univ.filter (viable π G)

def weight (π : Equiv.Perm (Fin k)) (x y : Fin k → ℝ) (q : Quad k) :=
  if q.1 = q.2.2.2 then (1:ℝ)/3 else pathWeight x (y ∘ π) q.1 q.2.2.2

/-- Once the first arrow is given, the other two are forced. Starting
at the second or third arrow requires a continuation at the final vertex. -/
private theorem classify (noLoop : ∀ i, ¬ link π G i i) (h : viable π G (a,b,c,d))
    {q : Quad k} (same : arrows π q = arrows π (a,b,c,d)) :
    q = (a,b,c,d) ∨ a = d ∧ (q = (b,c,a,b) ∨ q = (c,a,b,c)) := by
  obtain ⟨u,v,r,s⟩ := q
  let C := arrows π (a,b,c,d)
  have sc : Simple C := (mem_filter.mp (mem_filter.mp (into noLoop h)).1).2.2.2.2
  have next {i j l} (hj : (i,π j) ∈ C) (hl : (i,π l) ∈ C) : j = l :=
    π.injective (congrArg Prod.snd (sc.tail _ hj _ hl rfl))
  have first : (a,π b) ∈ C := by simp [C,arrows]
  have second : (b,π c) ∈ C := by simp [C,arrows]
  have third : (c,π d) ∈ C := by simp [C,arrows]
  have close {j} (hj : (d,π j) ∈ C) : a = d := by
    have bd : b ≠ d := h.2.2.2.2
    have cd := (distinct noLoop h).2.2
    simp only [C,arrows,mem_insert,mem_singleton,Prod.mk.injEq] at hj
    rcases hj with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · exact e.symm
    · exact (bd e.symm).elim
    · exact (cd e.symm).elim
  have hu : (u,π v) ∈ C := by rw [show C = _ from same.symm]; simp [arrows]
  have hv : (v,π r) ∈ C := by rw [show C = _ from same.symm]; simp [arrows]
  have hr : (r,π s) ∈ C := by rw [show C = _ from same.symm]; simp [arrows]
  simp only [C,arrows,mem_insert,mem_singleton,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at hu
  rcases hu with ⟨eu,ev⟩|⟨eu,ev⟩|⟨eu,ev⟩ <;> subst u <;> subst v
  · have er := next hv second
    subst r
    exact .inl (by rw [next hr third])
  · have er := next hv third
    subst r
    have eq := close hr
    subst d
    exact .inr ⟨rfl,.inl (by rw [next hr first])⟩
  · have eq := close hv
    subst d
    have er := next hv first
    subst r
    exact .inr ⟨rfl,.inr (by rw [next hr second])⟩

theorem fiber (noLoop : ∀ i, ¬ link π G i i) (h : viable π G (a,b,c,d)) :
    (roots π G).filter (fun q => arrows π q = arrows π (a,b,c,d)) =
      if a = d then {(a,b,c,d), (b,c,a,b), (c,a,b,c)} else {(a,b,c,d)} := by
  ext q
  constructor
  · intro hq
    rcases classify noLoop h (mem_filter.mp hq).2 with eq | ⟨eq,rot⟩
    · subst q
      split <;> simp
    · rw [if_pos eq]
      exact mem_insert.mpr (.inr (mem_insert.mpr (rot.imp_right mem_singleton.mpr)))
  · intro hq
    have base : (a,b,c,d) ∈ roots π G := mem_filter.mpr ⟨mem_univ _,h⟩
    split at hq
    · next eq =>
      subst d
      obtain ⟨ab,bc,ca⟩ := distinct noLoop h
      obtain ⟨l₁,l₂,l₃,_,_⟩ := h
      rcases mem_insert.mp hq with rfl | t
      · exact mem_filter.mpr ⟨base,rfl⟩
      rcases mem_insert.mp t with rfl | t
      · have viable' : viable π G (b,c,a,b) := ⟨l₂,l₃,l₁,ab.symm,bc.symm⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,viable'⟩, ?_⟩
        ext e
        simp [arrows, or_comm, or_left_comm]
      · rw [mem_singleton.mp t]
        have viable' : viable π G (c,a,b,c) := ⟨l₃,l₁,l₂,bc.symm,ca.symm⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,viable'⟩, ?_⟩
        ext e
        simp [arrows, or_comm, or_assoc]
    · rw [mem_singleton.mp hq]
      exact mem_filter.mpr ⟨base,rfl⟩

/-- Each cycle has three distinct roots with weight one third each. -/
theorem fiber_sum (noLoop : ∀ i, ¬ link π G i i) (h : viable π G (a,b,c,d))
    (x y : Fin k → ℝ) :
    (∑ q ∈ (roots π G).filter (fun q => arrows π q = arrows π (a,b,c,d)), weight π x y q) =
      if a = d then 1 else pathWeight x (y ∘ π) a d := by
  rw [fiber noLoop h]
  by_cases eq : a = d
  · subst d
    obtain ⟨ab,bc,ca⟩ := distinct noLoop h
    rw [if_pos rfl,if_pos rfl,sum_insert (by simp [ab,ca.symm]),
      sum_insert (by simp [bc]),sum_singleton]
    norm_num [weight]
  · simp [eq,weight]

end Noncomputability.Sampling.Pivot.RootTriple

end

/-! ## The contribution of all three-arrow walks -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Classical

variable {k : ℕ}

namespace RootTriple

private theorem exterior {π : Equiv.Perm (Fin k)} {G : Edges k} {a b c d : Fin k}
    (noLoop : ∀ i, ¬ link π G i i) (h : viable π G (a,b,c,d))
    (x y : Fin k → ℝ) (z : ℝ) :
    walkValue π x y z (arrows π (a,b,c,d)) =
      z^3 * (if a = d then 1 else pathWeight x (y ∘ π) a d) := by
  let C := arrows π (a,b,c,d)
  have tails : vertices π C = insert d (C.image Prod.fst) := by
    ext i
    simp [C,arrows,vertices,biUnion_insert,ends,or_left_comm,or_comm]
  have heads : (vertices π C).image π = insert (π a) (C.image Prod.snd) := by
    rw [tails]
    ext i
    simp [C,arrows,or_comm,or_assoc]
  have size := (mem_filter.mp (into noLoop h)).2
  rw [walkValue,size,heads,tails]
  by_cases eq : a = d
  · have usedX : d ∈ C.image Prod.fst := by simp [C,arrows,eq]
    have usedY : π a ∈ C.image Prod.snd := by simp [C,arrows,eq]
    rw [if_pos eq, insert_eq_of_mem usedX, insert_eq_of_mem usedY,
      Finset.sdiff_self, Finset.sdiff_self, prod_empty, prod_empty, mul_one]
  · obtain ⟨ab,_,cd⟩ := distinct noLoop h
    have ac : a ≠ c := h.2.2.2.1
    have bd : b ≠ d := h.2.2.2.2
    have freeX : d ∉ C.image Prod.fst := by simp [C,arrows,Ne.symm eq,bd.symm,cd.symm]
    have freeY : π a ∉ C.image Prod.snd := by simp [C,arrows,ab,ac,eq]
    rw [if_neg eq, insert_sdiff_cancel freeX, insert_sdiff_cancel freeY,
      prod_singleton, prod_singleton]
    rfl

private theorem rooted (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) :
    rootThree π G x y = ∑ q ∈ roots π G, weight π x y q := by
  rw [roots,sum_filter]
  simp only [Quad,Fintype.sum_prod_type,rootThree,weight,viable]

end RootTriple

open RootTriple

/-- Each three-arrow path is counted once, and each cycle contributes
one third at each of its three roots. -/
theorem layer_three (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) (z : ℝ)
    (noLoop : ∀ i, ¬ link π G i i) :
    layer π G x y z 3 = z^3 * rootThree π G x y := by
  have maps (q) (member : q ∈ roots π G) :
      arrows π q ∈ (shortSets π G).filter (fun C => C.card = 3) :=
    into noLoop (mem_filter.mp member).2
  rw [layer,rooted,← sum_fiberwise_of_maps_to maps (weight π x y),mul_sum]
  refine sum_congr rfl fun C h => ?_
  obtain ⟨⟨a,b,c,d⟩,good,rfl⟩ := represents noLoop h
  rw [exterior noLoop good, fiber_sum noLoop good]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RootedValue -/
section
/-! # The contribution through length three as a sum over rooted walks -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {k : ℕ}
private theorem layers (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) (z : ℝ) :
    shortValue π G x y z =
      layer π G x y z 1 + layer π G x y z 2 + layer π G x y z 3 := by
  unfold shortValue layer
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun C h => ?_
  obtain ⟨_,ne,_,short,_⟩ := mem_filter.mp h
  have := card_pos.mpr ne
  have len : C.card = 1 ∨ C.card = 2 ∨ C.card = 3 := by omega
  rcases len with l|l|l <;> simp [l]

variable (π : Equiv.Perm (Fin k)) (G : Edges k) (x y : Fin k → ℝ) (z : ℝ)
    (noLoop : ∀ i, ¬ link π G i i)
include noLoop

/-- Every open interval occurs once, while a closed walk of length
two or three occurs once for each of its possible starting vertices. -/
theorem rooted_value :
    shortValue π G x y z = z * rootOne π G x y +
      z^2 * rootTwo π G x y + z^3 * rootThree π G x y := by
  rw [layers,layer_one π G x y z noLoop,layer_two π G x y z noLoop,
    layer_three π G x y z noLoop,pow_one]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RootLift -/
section
/-! # Lifting rooted type walks to the physical ports -/

namespace Noncomputability.Sampling.Pivot
open PermutationTest Finset
open scoped Classical

variable {n N k : ℕ} (H : Edges k) (e : Repair.Port n (Fin k) ≃ Fin N) (G : Edges N)
    (copies : ∀ u v, (e u,e v) ∈ G ↔ u.1 = v.1 ∧ (u.2,v.2) ∈ H)
    (σ : Fin k → Perm n) (x y : Fin k → ℝ)

private theorem port_sum (g : Fin N → ℝ) :
    (∑ i, g i) = ∑ a : Fin k, ∑ v : Site n, g (e (v,a)) := by
  rw [← e.sum_comp g, Fintype.sum_prod_type, sum_comm]

private theorem guard_sum {I : Type} [Fintype I] (p : Prop) [Decidable p] (f : I → ℝ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases h : p <;> simp [h]

private theorem lifted_weight (a b : Fin k) (v u : Site n) :
    pathWeight (portLift e x) (portLift e y ∘ matchLift e σ) (e (v,a)) (e (u,b)) =
      pathWeight x y a b := by
  simp [pathWeight, portLift, matchLift, Repair.typed]

include copies

/-- There is a unique next site for a prescribed target type. The physical
matching uses the inverse permutation, so the walk itself applies σ. -/
private theorem step_sum (v : Site n) (a : Fin k) (f : Fin N → ℝ) :
    (∑ j, if link (matchLift e σ) G (e (v,a)) j then f j else 0) =
      ∑ b, if (a,b) ∈ H then f (e (σ b v,b)) else 0 := by
  rw [port_sum e]
  refine sum_congr rfl fun b _ => ?_
  have lk (u : Site n) : link (matchLift e σ) G (e (v,a)) (e (u,b)) ↔
      σ b v = u ∧ (a,b) ∈ H := by
    simp only [link, matchLift, Equiv.trans_apply, Equiv.symm_apply_apply, Repair.typed,
      Equiv.coe_fn_mk, copies, Equiv.eq_symm_apply]
  simp_rw [lk, ite_and]
  simp

theorem lift_one :
    rootOne (matchLift e σ) G (portLift e x) (portLift e y) =
      (n+1:ℝ)*rootOne 1 H x y := by
  rw [rootOne, port_sum e, rootOne, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [step_sum H e G copies σ, lifted_weight]
  simp [link,Site]

theorem lift_two :
    rootTwo (matchLift e σ) G (portLift e x) (portLift e y) = liftedTwo H σ x y := by
  rw [rootTwo, port_sum e, liftedTwo]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [ite_and, guard_sum, step_sum H e G copies σ]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases ab : (a,b) ∈ H
  · simp only [ab, if_true]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases bc : (b,c) ∈ H
    · simp only [bc, if_true]
      refine sum_congr rfl fun v _ => ?_
      simp only [lifted_weight, e.apply_eq_iff_eq, Prod.mk.injEq, pairWeight, and_comm]
    · simp [bc]
  · simp [ab]

theorem lift_three :
    rootThree (matchLift e σ) G (portLift e x) (portLift e y) = liftedThree H σ x y := by
  rw [rootThree, port_sum e, liftedThree]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [ite_and, guard_sum, step_sum H e G copies σ]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases ab : (a,b) ∈ H
  · simp only [ab, if_true]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases bc : (b,c) ∈ H
    · simp only [bc, if_true]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      by_cases cd : (c,d) ∈ H
      · simp only [cd, if_true]
        refine sum_congr rfl fun v _ => ?_
        simp only [lifted_weight, ne_eq, e.apply_eq_iff_eq, Prod.mk.injEq, tripleWeight,
          ← ite_and, and_comm, not_and_or]
      · simp [cd]
    · simp [bc]
  · simp [ab]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ShortDefect -/
section
/-! # The finite part of the lost-cycle inequality -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The finite part of (12). Each site carries one copy of the type
graph. The permutation at the second port is inverted when it is used
as a matching from first to second ports. -/
theorem short_defect {n N k Δ : ℕ} (R : PermutationTest.Relations (Fin k))
    (cycles : R.ShortCycles) (H : Edges k)
    (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
    (outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ)
    (indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ)
    (e : Repair.Port n (Fin k) ≃ Fin N) (G : Edges N)
    (copies : ∀ u v, (e u,e v) ∈ G ↔ u.1 = v.1 ∧ (u.2,v.2) ∈ H)
    (σ : Fin k → PermutationTest.Perm n) (x y : Fin k → ℝ)
    (first : ∀ i, x i ∈ Set.Icc (4/5 : ℝ) 1) (second : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (z : ℝ) (nonneg : 0 ≤ z) (small : 80 * (Δ:ℝ) * z ≤ 7) :
    let π := (e.symm.trans (Repair.typed σ)).trans e
    let cost := shortValue π G (fun i => x (e.symm i).2) (fun i => y (e.symm i).2) z
    let baseline := (n+1:ℝ) * shortValue 1 H x y z
    cost ≤ baseline - (n+1:ℝ)/4 * (z^2 * R.D₂ σ + z^3 * R.D₃ σ) ∧
      (R.D₂ σ = 0 → R.D₃ σ = 0 → cost = baseline) := by
  have loopless : ∀ i, ¬ link 1 H i i := fun i h => cycles.loopless i ((types i i).mp h)
  have noLoop : ∀ i, ¬ link (matchLift e σ) G i i := by
    intro i hi
    obtain ⟨p,rfl⟩ := e.surjective i
    have link' : (e p,e (Repair.typed σ p)) ∈ G := by
      simpa only [link,matchLift,Equiv.trans_apply,Equiv.symm_apply_apply] using hi
    exact loopless p.2 ((copies _ _).mp link').2
  have dp := pair_defect R cycles H types σ x y first second
  have dt := triple_defect R cycles H types outdeg indeg σ x y first second
  have h := defect_budget _ _ _ _ _ _ _ dp dt (R.D₂_nonneg σ) (R.D₃_nonneg σ)
    (by positivity) nonneg small
  change shortValue (matchLift e σ) G (portLift e x) (portLift e y) z ≤
      (n+1:ℝ) * shortValue 1 H x y z - (n+1:ℝ)/4 * (z^2 * R.D₂ σ + z^3 * R.D₃ σ) ∧
    (R.D₂ σ = 0 → R.D₃ σ = 0 →
      shortValue (matchLift e σ) G (portLift e x) (portLift e y) z =
      (n+1:ℝ) * shortValue 1 H x y z)
  rw [rooted_value _ _ _ _ _ noLoop, rooted_value _ _ _ _ _ loopless,
    lift_one H e G copies, lift_two H e G copies, lift_three H e G copies]
  constructor
  · linarith only [h.1]
  · intro d₂ d₃
    linarith only [h.2 d₂ d₃]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TraceTransfer -/
section
/-! # Components untouched by a change of the matching -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

variable {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {E C : Edges n}

private theorem same_ends (agree : ∀ i ∈ vertices σ C, σ i = τ i)
    (e) (he : e ∈ C) : ends σ e = ends τ e := by
  have hv : σ.symm e.2 ∈ vertices σ C := mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
  have eq : σ.symm e.2 = τ.symm e.2 := by
    apply τ.injective
    rw [← agree _ hv,σ.apply_symm_apply,τ.apply_symm_apply]
  rw [ends,ends,eq]

theorem vertices_transfer (agree : ∀ i ∈ vertices σ C, σ i = τ i) :
    vertices σ C = vertices τ C :=
  biUnion_congr rfl (same_ends agree)

/-- No outside arrow can become incident to a component on whose
vertices the two matchings agree. -/
theorem Component.transfer (hc : Component σ E C)
    (agree : ∀ i ∈ vertices σ C, σ i = τ i) : Component τ E C := by
  refine ⟨hc.sub,hc.nonempty,?_,?_⟩
  · intro A sub nonempty proper
    obtain ⟨e,he,i,hi,hA⟩ := hc.conn A sub nonempty proper
    rw [same_ends agree e (mem_sdiff.mp he).1] at hi
    have eq : vertices σ A = vertices τ A :=
      vertices_transfer (fun j hj => agree j (vertices_mono sub hj))
    exact ⟨e,he,i,hi,eq ▸ hA⟩
  · intro e he i hi hv
    rw [← vertices_transfer agree] at hv
    refine hc.closed e he i ?_ hv
    rcases mem_insert.mp hi with h | h
    · exact mem_insert.mpr (.inl h)
    · have eq : τ i = e.2 := τ.apply_eq_iff_eq_symm_apply.mpr (mem_singleton.mp h)
      exact mem_insert.mpr (.inr (mem_singleton.mpr
        (σ.apply_eq_iff_eq_symm_apply.mp ((agree i hv).trans eq))))

/-- The exterior ports and hence the loss are unchanged. The two
traces chosen by the definition of endpointLoss need not coincide. -/
theorem Component.equal_loss (hc : Component σ E C)
    (agree : ∀ i ∈ vertices σ C, σ i = τ i) (sc : Simple C) (a c : Widths n) :
    endpointLoss σ a c C = endpointLoss τ a c C := by
  have hd := hc.transfer agree
  have eq : (vertices σ C).image σ = (vertices σ C).image τ :=
    image_congr (fun i hi => agree i hi)
  rw [endpoint_product sc (trace_exists sc hc.conn hc.nonempty),
    endpoint_product sc (trace_exists sc hd.conn hd.nonempty), eq, vertices_transfer agree]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.WalkMean -/
section
/-! # Exact expected contribution of a path or cycle -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {G : Edges n} (exactA : T.ExactArrows G q)
include v exactA

/-- The exact expected contribution of one possible path or cycle.
The two exterior factors have their unconditional means. -/
theorem walk_mean (σ : Equiv.Perm (Fin n)) (C : Edges n)
    (sub : C ⊆ G) (sc : Simple C) (conn : Connected σ C) (ne : C.Nonempty) :
    (∑ z : Flags n, T.flagMass z * (if C ⊆ T.arrows z then
        endpointLoss σ (fun i => width (z.1 i)) (fun j => width (z.2 j)) C else 0)) =
      walkValue σ (meanFraction T.p) (meanFraction T.r) (q^2) C := by
  obtain ⟨f,hf⟩ := required_nominee C Prod.fst Prod.snd sc.tail
  obtain ⟨g,hg⟩ := required_nominee C Prod.snd Prod.fst sc.head
  have px (i) (hi : i ∈ C.image Prod.fst) : T.p i (.inr (f i)) = q := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    rw [hf e he]
    exact exactA.first e (sub he)
  have py (j) (hj : j ∈ C.image Prod.snd) : T.r j (.inr (g j)) = q := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [hg e he]
    exact exactA.second e (sub he)
  have lx := required_mean T.p v.pp (C.image Prod.fst) (vertices σ C) f q px
  have ly := required_mean T.r v.rr (C.image Prod.snd) ((vertices σ C).image σ) g q py
  have cx : (C.image Prod.fst).card = C.card :=
    card_image_of_injOn (fun e he u hu => sc.tail e he u hu)
  have cy : (C.image Prod.snd).card = C.card :=
    card_image_of_injOn (fun e he u hu => sc.head e he u hu)
  rw [cx] at lx
  rw [cy] at ly
  rw [walkValue,← pow_mul,mul_comm 2,pow_mul,sq]
  rw [show ∀ k x y : ℝ, k * k * (y*x) = (k*x)*(k*y) from fun _ _ _ => by ring,
      ← lx,← ly, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [T.forces exactA C sub f g hf hg,endpoint_product sc (trace_exists sc conn ne)]
  simp only [flagMass]
  by_cases hx : ∀ i ∈ C.image Prod.fst, x i = .inr (f i)
  · by_cases hy : ∀ j ∈ C.image Prod.snd, y j = .inr (g j)
    · simp only [if_pos (And.intro hx hy),if_pos hx,if_pos hy]
      ring
    · simp only [if_neg hy, if_neg (not_and_of_not_right _ hy),mul_zero]
  · simp only [if_neg hx, if_neg (not_and_of_not_left _ hx),mul_zero,zero_mul]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.GraphRematch -/
section
/-! # Charge changed components to their incident vertices -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {E C : Edges n}

theorem endpoint_unit (σ : Equiv.Perm (Fin n)) (a c : Widths n) (C : Edges n) :
    endpointLoss σ a c C ∈ Set.Icc (0:ℝ) 1 := by
  have unit (x) : 1 - fraction x ∈ Set.Icc (0:ℝ) 1 := by
    rcases x with _|(_|_) <;> norm_num [fraction]
  unfold endpointLoss
  split
  · dsimp only
    split
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨mul_nonneg (unit _).1 (unit _).1,
        (mul_le_of_le_one_right (unit _).1 (unit _).2).trans (unit _).2⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- An unchanged component is counted by the other matching. Otherwise
one changed vertex is enough to pay for the entire component. -/
theorem piece_move (hc : Component σ E C) (sc : Simple C) (τ : Equiv.Perm (Fin n))
    (a c : Widths n) :
    endpointLoss σ a c C ≤
      (if C ∈ pieces τ E then endpointLoss τ a c C else 0) +
        ∑ i ∈ vertices σ C, if i ∈ moved σ τ then (1:ℝ) else 0 := by
  by_cases agree : ∀ i ∈ vertices σ C, σ i = τ i
  · have h := hc.transfer agree
    obtain ⟨e,he⟩ := hc.nonempty
    have hit : C ∈ pieces τ E :=
      mem_image.mpr ⟨e,h.sub he,component_cluster h (mem_biUnion.mpr ⟨e,he,by simp [ends]⟩)⟩
    rw [hc.equal_loss agree sc a c,if_pos hit]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> simp)
  · push Not at agree
    obtain ⟨i,hi,ne⟩ := agree
    refine (endpoint_unit σ a c C).2.trans (le_add_of_nonneg_of_le ?_ ?_)
    · split
      · exact (endpoint_unit τ a c C).1
      · exact le_rfl
    · have hit : i ∈ moved σ τ := mem_filter.mpr ⟨mem_univ _,ne⟩
      exact (if_pos hit : (if i ∈ moved σ τ then (1:ℝ) else 0) = 1).symm.le.trans
        (single_le_sum (f := fun j => if j ∈ moved σ τ then (1:ℝ) else 0)
          (fun j _ => by by_cases h : j ∈ moved σ τ <;> simp [h]) hi)

/-- The first matching alone pays for the components that do not cancel. -/
theorem graph_move (simple : Simple E) (σ τ : Equiv.Perm (Fin n)) (a c : Widths n) :
    graphLoss σ a c E ≤ graphLoss τ a c E + ((moved σ τ ∩ vertices σ E).card : ℝ) := by
  have le := sum_le_sum (s := pieces σ E) fun C hC =>
    piece_move (piece_component hC) (simple.restrict (piece_component hC).sub) τ a c
  rw [sum_add_distrib,sum_piece_vertices,← sum_filter,← sum_filter] at le
  have swap : (vertices σ E).filter (fun i => i ∈ moved σ τ) = moved σ τ ∩ vertices σ E := by
    ext i
    simp [and_comm]
  rw [swap,sum_const,nsmul_eq_mul,mul_one] at le
  exact le.trans (add_le_add (sum_le_sum_of_subset_of_nonneg
    (fun _ hi => (mem_filter.mp hi).2) (fun C _ _ => (endpoint_unit τ a c C).1)) le_rfl)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.WalkSupport -/
section
/-! # Summing endpoint losses over connected subsets of realized arrows -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {a c : Widths n} {E C : Edges n}

/-- An arrow entering or leaving a proper connected part occupies one
of its exterior ports. The corresponding factor in the loss vanishes. -/
theorem endpoint_zero_of_not_piece (simple : Simple E)
    (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true)
    (sub : C ⊆ E) (ne : C.Nonempty) (conn : Connected σ C)
    (miss : C ∉ pieces σ E) : endpointLoss σ a c C = 0 := by
  have sc := simple.restrict sub
  rw [endpoint_product sc (trace_exists sc conn ne)]
  by_contra nonzero
  apply miss
  have hc : Component σ E C := by
    refine ⟨sub, ne, conn, ?_⟩
    intro e he i hi hv
    by_contra outside
    apply nonzero
    rcases mem_insert.mp hi with h | h
    · have unused : e.1 ∈ vertices σ C \ C.image Prod.fst := by
        refine mem_sdiff.mpr ⟨h ▸ hv, ?_⟩
        intro hit
        obtain ⟨f, hf, eq⟩ := mem_image.mp hit
        exact outside ((simple.tail f (sub hf) e he eq) ▸ hf)
      exact mul_eq_zero.mpr (.inr (prod_eq_zero unused (by simp [(full e he).1, fraction])))
    · have eq := σ.apply_eq_iff_eq_symm_apply.mpr (mem_singleton.mp h)
      have unused : e.2 ∈ (vertices σ C).image σ \ C.image Prod.snd := by
        refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i, hv, eq⟩, ?_⟩
        intro hit
        obtain ⟨f, hf, same⟩ := mem_image.mp hit
        exact outside ((simple.head f (sub hf) e he same) ▸ hf)
      exact mul_eq_zero.mpr (.inl (prod_eq_zero unused (by simp [(full e he).2, fraction])))
  obtain ⟨e, he⟩ := ne
  exact mem_image.mpr ⟨e, sub he, component_cluster hc
    (mem_biUnion.mpr ⟨e, he, by simp [ends]⟩)⟩

/-- The endpoint product already enforces maximality in the realized graph. -/
theorem graphLoss_subsets (σ : Equiv.Perm (Fin n)) (a c : Widths n) (E : Edges n)
    (simple : Simple E) (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true) :
    graphLoss σ a c E =
      ∑ C ∈ E.powerset.filter (fun C => C.Nonempty ∧ Connected σ C), endpointLoss σ a c C := by
  unfold graphLoss
  apply sum_subset
  · intro C h
    have hc := piece_component h
    exact mem_filter.mpr ⟨mem_powerset.mpr hc.sub, hc.nonempty, hc.conn⟩
  · intro C h miss
    obtain ⟨sub, ne, conn⟩ := mem_filter.mp h
    exact endpoint_zero_of_not_piece simple full (mem_powerset.mp sub) ne conn miss

/-- The same identity restricted to the first three lengths. -/
theorem graphLoss_short_subsets (σ : Equiv.Perm (Fin n)) (a c : Widths n) (E : Edges n)
    (simple : Simple E) (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true) :
    (∑ C ∈ (pieces σ E).filter (fun C => C.card ≤ 3), endpointLoss σ a c C) =
      ∑ C ∈ E.powerset.filter (fun C => C.Nonempty ∧ Connected σ C ∧ C.card ≤ 3),
        endpointLoss σ a c C := by
  apply sum_subset
  · intro C h
    obtain ⟨hit, short⟩ := mem_filter.mp h
    have hc := piece_component hit
    exact mem_filter.mpr ⟨mem_powerset.mpr hc.sub, hc.nonempty, hc.conn, short⟩
  · intro C h miss
    obtain ⟨sub, ne, conn, short⟩ := mem_filter.mp h
    exact endpoint_zero_of_not_piece simple full (mem_powerset.mp sub) ne conn
      (fun hit => miss (mem_filter.mpr ⟨hit, short⟩))

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.WalkSum -/
section
/-! # Regrouping the short contributions -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {G : Edges n} (exactA : T.ExactArrows G q)
include v exactA

/-- Sum over possible connected sets by testing their inclusion in the
actual arrow list. Nonmaximal paths have a used exterior port, hence
zero contribution. -/
theorem short_realized (σ : Equiv.Perm (Fin n)) (z : Flags n) :
    (∑ C ∈ shortSets σ G, if C ⊆ T.arrows z then
      endpointLoss σ (fun i => width (z.1 i)) (fun j => width (z.2 j)) C else 0) =
    ∑ C ∈ (pieces σ (T.arrows z)).filter (fun C => C.card ≤ 3),
      endpointLoss σ (fun i => width (z.1 i)) (fun j => width (z.2 j)) C := by
  have sc := T.simple_flags v z
  have full (e) (he : e ∈ T.arrows z) :
      width (z.1 e.1) = some true ∧ width (z.2 e.2) = some true := by
    obtain ⟨_,x,y⟩ := (exactA.rule z e).mp he
    simp [x,y,Noncomputability.Sampling.Nomination.width]
  rw [graphLoss_short_subsets _ _ _ _ sc full,← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext C
  simp only [shortSets,mem_filter,mem_powerset]
  constructor
  · rintro ⟨⟨_,ne,conn,len,_⟩,sub⟩
    exact ⟨sub,ne,conn,len⟩
  · rintro ⟨sub,ne,conn,len⟩
    exact ⟨⟨fun e he => ((exactA.rule z e).mp (sub he)).1,ne,conn,len,sc.restrict sub⟩,sub⟩

/-- Averaging the sum of the short components. -/
theorem short_mean (σ : Equiv.Perm (Fin n)) :
    shortValue σ G (meanFraction T.p) (meanFraction T.r) (q^2) =
    ∑ z : Flags n, T.flagMass z * ∑ C ∈ (pieces σ (T.arrows z)).filter (fun C => C.card ≤ 3),
      endpointLoss σ (fun i => width (z.1 i)) (fun j => width (z.2 j)) C := by
  simp only [← T.short_realized v exactA σ, mul_sum]
  rw [sum_comm (s := (univ : Finset (Flags n)))]
  unfold shortValue
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨sub,ne,conn,_,sc⟩ := mem_filter.mp hc
  exact (T.walk_mean v exactA σ C (mem_powerset.mp sub) sc conn ne).symm

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.LongPieces -/
section
/-! # One four-arrow run pays for each long component -/

namespace Noncomputability.Sampling.Pivot
open Nomination Finset

/-- The long-arrow bound has a factor four. Each long component has
at least four arrows, so the component count needs no such factor. -/
theorem long_pieces_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Edges n) (simple : Simple E) :
    ((pieces σ E).filter (fun C => ¬ C.card ≤ 3)).card ≤ (runs σ E).card := by
  let long (e : Fin n × Fin n) : ℕ := if 4 ≤ (cluster σ E e.1).card then 1 else 0
  have step (C) (hC : C ∈ pieces σ E) :
      4 * (if ¬ C.card ≤ 3 then 1 else 0) ≤ ∑ e ∈ C, long e := by
    split
    · next h =>
      have unit (e) (he : e ∈ C) : long e = 1 := by
        have hv : e.1 ∈ vertices σ C := mem_biUnion.mpr ⟨e,he,by simp [ends]⟩
        unfold long
        rw [component_cluster (piece_component hC) hv, if_pos (by omega)]
      rw [sum_congr rfl unit, sum_const, smul_eq_mul, mul_one, mul_one]
      omega
    · simp
  have total := sum_le_sum step
  rw [← mul_sum, sum_boole, sum_pieces] at total
  unfold long at total
  rw [sum_boole] at total
  simp only [Nat.cast_id] at total
  have bound := total.trans (run_bound (σ := σ) simple)
  omega

/-- Keeping only components of length at most three underestimates the
loss by at most the number of four-arrow runs. -/
theorem short_loss {n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n) (E : Edges n)
    (simple : Simple E) :
    graphLoss σ a c E -
      (∑ C ∈ (pieces σ E).filter (fun C => C.card ≤ 3), endpointLoss σ a c C) ∈
      Set.Icc (0:ℝ) ((runs σ E).card : ℝ) := by
  have partition := sum_filter_add_sum_filter_not (pieces σ E) (fun C => C.card ≤ 3)
    (endpointLoss σ a c)
  rw [graphLoss, ← partition, add_sub_cancel_left]
  refine ⟨sum_nonneg (fun C _ => (endpoint_unit σ a c C).1), ?_⟩
  refine (sum_le_sum (fun C _ => (endpoint_unit σ a c C).2)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast long_pieces_le σ E simple

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.FirstEdgesModel -/
section
/-! # Arrows allowed by the first list -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Classical

variable {n Δ : ℕ}

/-- The first list alone bounds the number of continuations at each step. -/
def firstEdges (G : Nomination.Graph n Δ) : Edges n :=
  univ.filter fun e => e.2 ∈ G.first e.1

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RunProbabilityCount -/
section
/-! # Counting possible runs of four consecutive arrows -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Classical

variable {n Δ : ℕ}

/-- A run is determined by its starting vertex and four positions in
the local nomination lists. Closing up at the end is allowed. -/
theorem count_runs (G : Nomination.Graph n Δ) (σ : Equiv.Perm (Fin n)) :
    (runs σ (firstEdges G)).card ≤ n * Δ^4 := by
  let R := runs σ (firstEdges G)
  have spec (w : ↥R) := (mem_filter.mp w.property).2
  have ok (w : ↥R) (k : Fin 4) : (w.val k).2 ∈ G.first (w.val k).1 :=
    (mem_filter.mp ((spec w).2.1 k)).2
  let idx (i : Fin n) : ↥(G.first i) ↪ Fin Δ :=
    (G.first i).equivFin.toEmbedding.trans (Fin.castLEEmb (G.first_degree i))
  let code (w : ↥R) : Fin n × (Fin 4 → Fin Δ) :=
    ((w.val 0).1,fun k => idx (w.val k).1 ⟨(w.val k).2,ok w k⟩)
  have recover (i j i' j' : Fin n) (h : j ∈ G.first i) (h' : j' ∈ G.first i')
      (src : i = i') (same : idx i ⟨j,h⟩ = idx i' ⟨j',h'⟩) : j = j' := by
    subst i'
    exact congrArg Subtype.val ((idx i).injective same)
  have inj : Function.Injective code := by
    intro w z eq
    have step (k : Fin 4) (src : (w.val k).1 = (z.val k).1) : w.val k = z.val k :=
      Prod.ext src (recover _ _ _ _ (ok w k) (ok z k) src (congrFun (congrArg Prod.snd eq) k))
    apply Subtype.ext
    funext k
    induction k using Fin.induction with
    | zero =>
      have start := congrArg Prod.fst eq
      exact step _ start
    | succ k ih =>
      refine step _ (σ.injective ?_)
      rw [← (spec w).2.2 k.castSucc k.succ rfl, ← (spec z).2.2 k.castSucc k.succ rfl, ih]
  simpa only [R, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    using Fintype.card_le_of_injective code inj

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.RunProbability -/
section
/-! # Expected number of runs of four distinct executed arrows -/

namespace Noncomputability.Sampling.Pivot.Test
open Nomination Finset
open scoped Classical

variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ)

include v

private theorem fixed_run (d : D) (σ : Equiv.Perm (Fin n)) (w : Four n)
    (hw : w ∈ runs σ (firstEdges T.G)) :
    (∑ s : Flags n, if w ∈ runs σ (T.arrows s) then T.w (d,s) else 0) ≤
      T.base d * q^8 := by
  let C : Edges n := univ.image w
  have size : C.card = 4 := by
    unfold C
    rw [card_image_of_injective _ (mem_filter.mp hw).2.1,
      card_univ, Fintype.card_fin]
  have bound := T.fixed_mass v d C (fun s => w ∈ runs σ (T.arrows s)) (by
    intro s hs e he
    obtain ⟨k,_,rfl⟩ := mem_image.mp he
    exact v.executed (d,s) (w k) ((mem_filter.mp hs).2.2.1 k))
  rw [size] at bound
  exact bound

private theorem runs_given (d : D) (σ : Equiv.Perm (Fin n)) :
    (∑ s : Flags n, T.w (d,s) * ((runs σ (T.arrows s)).card : ℝ)) ≤
      T.base d * (n*Δ^4*q^8) := by
  let R := runs σ (firstEdges T.G)
  have sub (s : Flags n) : runs σ (T.arrows s) ⊆ R := by
    intro w hw
    obtain ⟨inj,edges,step⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,inj,fun i => ?_,step⟩
    exact mem_filter.mpr ⟨mem_univ _,(v.executed (d,s) _ (edges i)).1⟩
  have count (s : Flags n) : T.w (d,s) * ((runs σ (T.arrows s)).card : ℝ) =
      ∑ w ∈ R, if w ∈ runs σ (T.arrows s) then T.w (d,s) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub s), sum_const,
      nsmul_eq_mul, mul_comm]
  simp_rw [count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _w ∈ R, T.base d * q^8 := sum_le_sum fun w hw => T.fixed_run v d σ w hw
    _ = (R.card : ℝ) * (T.base d * q^8) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((n:ℝ)*Δ^4) * (T.base d * q^8) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (v.pos d) (by positivity))
      exact_mod_cast count_runs T.G σ
    _ = _ := by ring

/-- The matching may depend on the base sample. Conditional on that
sample, every run requires eight fixed nominations. -/
theorem expected_runs (π : Rule b n) :
    (∑ t, T.w t * ((runs (T.σ π t.1) (T.arrows t.2)).card : ℝ)) ≤
      (n:ℝ)*Δ^4*q^8 := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) fun d _ => T.runs_given v d (T.σ π d)).trans_eq ?_
  rw [← sum_mul, v.one, one_mul]

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.ShortExpansion -/
section
/-! # The short-component expansion and the four-arrow remainder -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D : Type} [Fintype D] {b n Δ : ℕ} (T : Test D b n Δ) {q κ : ℝ}
    (v : T.Valid q κ) {G : Edges n} (exactA : T.ExactArrows G q)
include v

/-- The run estimate on the public choices alone. -/
theorem flag_runs (σ : Equiv.Perm (Fin n)) :
    (∑ z, T.flagMass z * ((runs σ (T.arrows z)).card : ℝ)) ≤ (n:ℝ)*Δ^4*q^8 := by
  refine le_trans (le_of_eq ?_) (T.expected_runs v (fun _ => σ))
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_lhs => rw [← one_mul (∑ z, T.flagMass z * ((runs σ (T.arrows z)).card : ℝ)),← v.one,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc]
  rfl

include exactA
/-- The contribution of all short paths and cycles at fixed matching.
Both error terms in a comparison belong to the same nonnegative interval. -/
theorem short_expansion (σ : Equiv.Perm (Fin n)) :
    T.meanLoss σ - shortValue σ G (meanFraction T.p) (meanFraction T.r) (q^2)
      ∈ Set.Icc (0:ℝ) ((n:ℝ)*Δ^4*q^8) := by
  rw [T.short_mean v exactA σ,meanLoss,← sum_sub_distrib]
  simp only [← mul_sub]
  have point (z : Flags n) := short_loss σ (fun i => width (z.1 i))
    (fun j => width (z.2 j)) (T.arrows z) (T.simple_flags v z)
  exact ⟨sum_nonneg (fun z _ => mul_nonneg (T.flagMass_nonneg v z) (point z).1),
    (sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
      (point z).2 (T.flagMass_nonneg v z))).trans (T.flag_runs v σ)⟩

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ShortComparison -/
section
/-! # Reducing the comparison to a finite sum up to length three -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace Test
variable {D D₀ : Type} [Fintype D] [Fintype D₀] {b n k m Δ : ℕ}
    (T : Test D b n Δ) (U : Test D₀ b k Δ) {q κ : ℝ}
    (v : T.Valid q κ) (u : U.Valid q κ)
    {G : Edges n} {H : Edges k} (x : T.ExactArrows G q) (y : U.ExactArrows H q)
    (σ : Equiv.Perm (Fin n)) (size : n = m*k)
include v u x y size

/-- Compare two experiments through length three, with a single tail
allowance even in the two-sided estimate. -/
theorem short_difference :
    |(T.meanLoss σ - m * U.meanLoss 1) -
      (shortValue σ G (meanFraction T.p) (meanFraction T.r) (q^2) -
        m * shortValue 1 H (meanFraction U.p) (meanFraction U.r) (q^2))| ≤
      (n:ℝ)*Δ^4*q^8 := by
  obtain ⟨lo,hi⟩ := T.short_expansion v x σ
  obtain ⟨lo₀,hi₀⟩ := U.short_expansion u y 1
  have ma := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) lo₀
  have mb := mul_le_mul_of_nonneg_left hi₀ (Nat.cast_nonneg (α := ℝ) m)
  have count : (n:ℝ)*Δ^4*q^8 = m * ((k:ℝ)*Δ^4*q^8) := by
    rw [size,Nat.cast_mul]
    ring
  rw [abs_le]
  constructor
  · linarith only [count,mb,lo]
  · linarith only [hi,ma]

/-- Reduction of (12) to a finite inequality for short sets. -/
theorem short_comparison (loss : ℝ)
    (h : shortValue σ G (meanFraction T.p) (meanFraction T.r) (q^2) ≤
      m * shortValue 1 H (meanFraction U.p) (meanFraction U.r) (q^2) - loss) :
    T.meanLoss σ ≤ m * U.meanLoss 1 - loss + (n:ℝ)*Δ^4*q^8 := by
  have bound := (abs_le.mp (T.short_difference U v u x y σ size)).2
  linarith only [h,bound]

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BrokenCycle -/
section
/-! # Comparison loss for a repaired assignment at every blocklength -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A local draw is absent, half visible or fully visible. -/
theorem meanFraction_mem {k : ℕ} (p : Fin k → Nomination.Port k → ℝ) (nn : ∀ i u, 0 ≤ p i u)
    (one : ∀ i, ∑ u, p i u = 1) (i : Fin k) : meanFraction p i ∈ Set.Icc (0:ℝ) 1 := by
  have unit (c : Option Bool) : fraction c ∈ Set.Icc (0:ℝ) 1 := by
    rcases c with _|(_|_) <;> norm_num [fraction]
  exact ⟨sum_nonneg fun u _ => mul_nonneg (nn i u) (unit _).1,
    (sum_le_sum (fun u _ => mul_le_of_le_one_right (nn i u) (unit (width u)).2)).trans_eq (one i)⟩

namespace Test
open PermutationTest

/-- Equation (12), including the two-sided estimate when no relation is
broken. The one-site and lifted experiments have the same marginal
widths at every copy of a given type. -/
theorem broken_cycle {n N k Δ b : ℕ} {D D₀ : Type} [Fintype D] [Fintype D₀]
    (T : Test D b N Δ) (U : Test D₀ b k Δ) {q κ : ℝ}
    (v : T.Valid q κ) (u : U.Valid q κ)
    (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (H : Edges k) (types : ∀ i j, (i,j) ∈ H ↔ R.Arrow i j)
    (outdeg : ∀ i, (univ.filter fun j => (i,j) ∈ H).card ≤ Δ)
    (indeg : ∀ j, (univ.filter fun i => (i,j) ∈ H).card ≤ Δ)
    (e : Repair.Port n (Fin k) ≃ Fin N) (G : Edges N)
    (copies : ∀ i j, (e i,e j) ∈ G ↔ i.1 = j.1 ∧ (i.2,j.2) ∈ H)
    (x : T.ExactArrows G q) (y : U.ExactArrows H q)
    (left : ∀ i, meanFraction T.p (e i) = meanFraction U.p i.2)
    (right : ∀ i, meanFraction T.r (e i) = meanFraction U.r i.2)
    (first : ∀ i, 4/5 ≤ meanFraction U.p i)
    (small : 80 * (Δ:ℝ) * q^2 ≤ 7) (σ : Fin k → Perm n) :
    let π := (e.symm.trans (Repair.typed σ)).trans e
    let z := q^2
    T.meanLoss π ≤ (n+1:ℝ) * U.meanLoss 1 - (n+1:ℝ)/4 * (z^2 * R.D₂ σ + z^3 * R.D₃ σ) +
      N * (Δ:ℝ)^4 * z^4 ∧
    (R.D₂ σ = 0 → R.D₃ σ = 0 →
      |T.meanLoss π - (n+1:ℝ) * U.meanLoss 1| ≤ N * (Δ:ℝ)^4 * z^4) := by
  let π := (e.symm.trans (Repair.typed σ)).trans e
  have len : N = (n+1)*k := by
    simpa [Repair.Port,Site,Fintype.card_prod] using (Fintype.card_congr e).symm
  have fx : meanFraction T.p = fun i => meanFraction U.p (e.symm i).2 := by
    funext i
    simpa using left (e.symm i)
  have fy : meanFraction T.r = fun i => meanFraction U.r (e.symm i).2 := by
    funext i
    simpa using right (e.symm i)
  have rel := short_defect R cycles H types outdeg indeg e G copies σ
    (meanFraction U.p) (meanFraction U.r)
    (fun i => ⟨first i,(meanFraction_mem U.p u.hp.nonneg u.pp i).2⟩)
    (meanFraction_mem U.r u.hr.nonneg u.rr) (q^2) (sq_nonneg q) small
  have tail := T.short_difference U v u x y π len
  rw [fx,fy,Nat.cast_add,Nat.cast_one] at tail
  have pow : (q^2)^4 = q^8 := by ring
  dsimp only
  rw [pow]
  constructor
  · have upper := (abs_le.mp tail).2
    dsimp only [π] at upper
    linarith only [upper,rel.1]
  · intro d₂ d₃
    have zero := rel.2 d₂ d₃
    dsimp only [π] at tail
    rw [zero,sub_self,sub_zero] at tail
    exact tail

end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellPlan -/
section
/-! # The two cancellations for a typed matching -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

/-- The two exterior ports have the same type as the checked position. -/
theorem check_identity (i : Fin r.n) (hi : i ∈ r.S) :
    checkCost r.π (meanFraction r.T.p) (meanFraction r.T.r) i =
      1 + if r.π i = i then 0 else r.γ (r.e.symm i).2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have h := r.rate _ (mem_product.mp hj).2
  rw [checkCost]
  split
  · simp
  · simp [π,Repair.typed,r.left,r.right]
    linarith only [h]

/-- Only the tail of (12) remains when both defects vanish. -/
theorem identity_loss (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    (m+1:ℝ) * F - r.n * (Δ:ℝ)^4 * p^40 ≤ r.T.meanLoss r.π := by
  letI := r.fd
  letI := r.fd₀
  have tail := (r.T.broken_cycle r.U r.valid r.single r.R r.cycles r.H r.types
    r.outdeg r.indeg r.e r.G r.copies r.ordinary r.reference r.left r.right r.first
    small r.σ).2 r.pair r.triple
  rw [r.identity,show ((p^5)^2)^4 = p^40 by ring] at tail
  change _ ≤ r.T.meanLoss ((r.e.symm.trans (Repair.typed r.σ)).trans r.e)
  linarith only [(abs_le.mp tail).1]

/-- The fresh-word allowance is paid for by the erased checked pairs.
The deletion term is exact because the matching preserves types. -/
theorem after_checks (even : 2 ∣ b) (h : Flags r.n → Tables b r.n) :
    r.T.copyMean r.S r.π h + (b:ℝ)*(p^5)^6 *
      (∑ i ∈ r.S, (1 + if r.π i = i then 0 else r.γ (r.e.symm i).2)) ≤
      b * ((m+1:ℝ) * (initialWidth k p - deletionMean k p) - r.T.meanLoss r.π) := by
  letI := r.fd
  have typed (i) : (r.e.symm (r.π (r.e i))).2 = i.2 := by
    simp [π,Repair.typed]
  have bits := r.T.copy_mean r.valid even r.binary r.checked r.π h
  have widths := r.T.copy_width_typed r.valid r.π r.e typed
    (4/5 + rawRate p + rawRate p/2) (rawRate p) p (Repair.rate (k := k) p)
    (fun i => (r.left i).trans (r.initial _)) (fun i => (r.right i).trans (r.other _))
  have cost := sum_congr (s₁ := r.S) rfl r.check_identity
  rw [widths] at bits
  unfold initialWidth deletionMean
  unfold S at cost ⊢
  rw [cost] at bits
  linarith only [bits]

end BellPlan

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.NominalBits -/
section
/-! # Entropy of width labels and bounded-degree nomination flags -/

namespace Noncomputability.Sampling.Nomination
open Control Nonadditivity Finset

variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A] {n Δ : ℕ}

section
variable (w : Ω → ℝ) (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1)
include pos one

/-- A support restriction is needed only on samples of nonzero weight. -/
theorem support_bits (f : Ω → A) (S : Finset A) (support : ∀ t, w t ≠ 0 → f t ∈ S)
    (m : ℕ) (size : S.card ≤ m) : bits (law w f) ≤ QIT.log2 (m : ℝ) := by
  have zero (a) (ha : a ∉ S) : law w f a = 0 := by
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : w t = 0
    · simp [ht]
    · exact if_neg (fun e : f t = a => ha (e ▸ support t ht))
  have total : ∑ a, law w f a = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  let p (a : ↥S) := law w f a.val
  have nn (a) : 0 ≤ p a := sum_nonneg fun t _ => ite_nonneg (pos t) le_rfl
  have mass : ∑ a, p a = 1 := by
    rw [sum_coe_sort S (law w f), ← total]
    exact sum_subset (subset_univ S) fun a _ ha => zero a ha
  haveI : Nonempty ↥S := by
    by_contra h
    letI := not_nonempty_iff.mp h
    simp at mass
  have same : bits (law w f) = bits p := by
    unfold bits
    rw [sum_coe_sort S (fun a => QIT.xlog2 (law w f a))]
    exact congrArg Neg.neg (sum_subset (subset_univ S)
      fun a _ ha => by simp [zero a ha,QIT.xlog2]).symm
  rw [same, QIT.log2, le_div_iff₀ (Real.log_pos one_lt_two), bits,
    FlagEntropy.shannon_bits_to_nats]
  refine (Entropy.shannon_le_log_card p nn mass).trans (Real.log_le_log (by positivity) ?_)
  rw [Fintype.card_coe]
  exact_mod_cast size

/-- A sequence of n labels from an alphabet of size at most 2^k
costs at most kn bits, without any independence hypothesis. -/
theorem label_bits (f : Ω → Fin n → A) (k : ℕ) (size : Fintype.card A ≤ 2^k) :
    bits (law w f) ≤ (k : ℝ)*n := by
  have count : (univ : Finset (Fin n → A)).card ≤ 2^(k*n) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left size _
  refine (support_bits w pos one f univ (fun _ _ => mem_univ _) _ count).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', Nat.cast_mul]

/-- Each original or remaining width is absent, hashed, or full. -/
theorem width_bits (width : Ω → Fin n → Option Bool) :
    bits (law w width) ≤ 2*(n : ℝ) := by
  simpa only [Nat.cast_ofNat] using label_bits w pos one width 2 (by simp)

end

private def allowed (L : Fin n → Masks n) : Finset (Fin n → Port n) :=
  Fintype.piFinset (fun i => (univ : Finset (Option Bool)).disjSum (L i))

private theorem in_allowed (L : Fin n → Masks n) (x : Fin n → Port n)
    (support : ∀ i j, x i = .inr j → j ∈ L i) : x ∈ allowed L := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  cases h : x i with
  | inl a => simp
  | inr j => simpa using support i j h

private theorem allowed_size (L : Fin n → Masks n) (deg : ∀ i, (L i).card ≤ Δ) :
    (allowed L).card ≤ (Δ+3)^n := by
  rw [allowed, Fintype.card_piFinset]
  refine (prod_le_prod (fun _ _ => Nat.zero_le _) (g := fun _ => Δ+3) ?_).trans_eq ?_
  · intro i _
    rw [card_disjSum, card_univ, Fintype.card_option, Fintype.card_bool, add_comm]
    exact Nat.add_le_add_right (deg i) _
  · rw [prod_const, card_univ, Fintype.card_fin]

/-- The full pair of nomination vectors costs at most 2n log₂(Δ+3)
bits. At each port the graph allows Δ nominations and three abstentions. -/
theorem flag_bits {D : Type} [Fintype D] (w : Noncomputability.Sampling.Nomination.Trial D n → ℝ)
    (pos : ∀ t, 0 ≤ w t) (one : ∑ t, w t = 1) (G : Graph n Δ)
    (support : ∀ t, w t ≠ 0 →
      (∀ i j, t.2.1 i = .inr j → j ∈ G.first i) ∧
      (∀ j i, t.2.2 j = .inr i → i ∈ G.second j)) :
    bits (law w Prod.snd) ≤ 2*(n : ℝ)*QIT.log2 ((Δ : ℝ)+3) := by
  let S := allowed G.first ×ˢ allowed G.second
  have valid (t) (ht : w t ≠ 0) : t.2 ∈ S := by
    obtain ⟨hx,hy⟩ := support t ht
    exact mem_product.mpr ⟨in_allowed _ _ hx, in_allowed _ _ hy⟩
  have size : S.card ≤ (Δ+3)^(n+n) := by
    rw [card_product, pow_add]
    exact Nat.mul_le_mul (allowed_size G.first G.first_degree)
      (allowed_size G.second G.second_degree)
  refine (support_bits w pos one Prod.snd S valid _ size).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, QIT.log2, QIT.log2, Real.log_pow, Nat.cast_add]
  ring

end Noncomputability.Sampling.Nomination
end

/- Noncomputability.BellFresh -/
section
/-! # Fresh-string entropy at a matched input -/

namespace Noncomputability.Sampling.Pivot
open Control Sharing Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

section
variable {n m k : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n) (U : Finset (Fin k))
    (σ : Equiv.Perm (Fin n)) (w : Flags n) (c : Coins m k) (i : Repair.Port m (Fin k))

private theorem checked_rep (h : e i ∈ checks (representatives e U) w) : i ∈ univ ×ˢ U := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_filter.mp h).1
  exact e.injective eq ▸ hj

theorem bell_first : (i,false) ∈ bellSlots e U σ w c ↔ e i ∈ checks (representatives e U) w := by
  simp only [bellSlots,mem_filter,mem_product,mem_univ,and_true,true_and,true_or]
  exact ⟨fun h => h.2,fun h => ⟨(mem_product.mp (checked_rep e U w i h)).2,h⟩⟩

theorem bell_second : (i,true) ∈ bellSlots e U σ w c ↔
    e i ∈ checks (representatives e U) w ∧ c i = true ∧ σ (e i) ≠ e i := by
  simp only [bellSlots,mem_filter,mem_product,mem_univ,and_true,true_and,
    Bool.true_eq_false,false_or]
  exact ⟨fun h => h.2,fun h => ⟨(mem_product.mp (checked_rep e U w i h.1)).2,h⟩⟩

end

/-- The labels outside S are fixed, so projection to S is lossless
on the support. No independence or uniformity of the words is needed. -/
theorem bell_bits {m k b : ℕ} (S : Finset (Slot m k)) (F : Strings m k b → ℝ)
    (nn : ∀ x, 0 ≤ F x) (one : ∑ x, F x = 1)
    (zero : ∀ x, F x ≠ 0 → ∀ j ∉ S, x j = 0) :
    bits F ≤ (b:ℝ) * S.card := by
  let extend (x : ↥S → Word b) : Strings m k b :=
    fun i => if hi : i ∈ S then x ⟨i,hi⟩ else 0
  have supp (x) (hx : F x ≠ 0) : id x ∈ univ.image extend := by
    refine mem_image.mpr ⟨fun j => x j.val,mem_univ _,?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [extend,hi]
    · simp [extend,hi,zero x hx i hi]
  have size : (univ.image extend).card ≤ 2^(b*S.card) := by
    refine card_image_le.trans_eq ?_
    simp [Word,ZMod.card,pow_mul]
  have bound := support_bits F nn one id _ supp _ size
  have eq : law F id = F := by
    funext x
    rw [law,sum_eq_single_of_mem x (mem_univ _)]
    · exact if_pos rfl
    · exact fun y _ ne => if_neg ne
  rw [eq,Nat.cast_pow,Nat.cast_ofNat,QIT.log2,Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',Nat.cast_mul] at bound
  exact bound

namespace Test
variable {D : Type} [Fintype D] {n b Δ m k : ℕ} (T : Test D b n Δ)
    {q κ : ℝ} (v : T.Valid q κ) (e : Repair.Port m (Fin k) ≃ Fin n)
    (U : Finset (Fin k)) (h : T.ExactChecks (representatives e U) q)
    (γ : Fin k → ℝ) (p : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → ℝ) (coins : T.CoinLaw e U γ p)
    (σ : Equiv.Perm (Fin n))

omit [Fintype D] in
/-- For a matched pair of arrays, a fixed position cannot create a second
word. A coincidental match at a moved position only shrinks the support. -/
theorem live_subset_bell (t : Noncomputability.Sampling.Nomination.Trial D n) (c : Coins m k)
    (same : ∀ i, σ i = i → T.X t.1 i = T.Y t.1 i) :
    T.liveSlots e U t c ⊆ bellSlots e U σ t.2 c := by
  intro j hj
  obtain ⟨rep,hit,first | ⟨ok,ne⟩⟩ := mem_filter.mp hj
  · exact mem_filter.mpr ⟨rep,hit,Or.inl first⟩
  · refine mem_filter.mpr ⟨rep,hit,Or.inr ⟨ok,?_⟩⟩
    intro eq
    simp [agrees,same _ eq] at ne

include coins in
omit [Fintype D] in
private theorem bell_count (t : Noncomputability.Sampling.Nomination.Trial D n) :
    (∑ c, p t c * ((bellSlots e U σ t.2 c).card : ℝ)) =
      T.w t * ∑ i ∈ univ ×ˢ U, if e i ∈ checks (representatives e U) t.2 then
        (1 + if σ (e i) = e i then 0 else γ i.2) else 0 := by
  have each (c : Coins m k) : ((bellSlots e U σ t.2 c).card : ℝ) =
      ∑ i ∈ univ ×ˢ U, if e i ∈ checks (representatives e U) t.2 then
        (1 + if c i = true ∧ σ (e i) ≠ e i then (1:ℝ) else 0) else 0 := by
    rw [bellSlots,← sum_boole,sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    by_cases yes : e i ∈ checks (representatives e U) t.2 <;> simp [yes,add_comm]
  simp_rw [each,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  by_cases yes : e i ∈ checks (representatives e U) t.2
  · by_cases fixed : σ (e i) = e i
    · simp [yes,fixed,coins.mass]
    · have success := coins.success t i hi yes
      simp only [yes,if_true,if_false,ne_eq,fixed,not_false_eq_true,and_true,
        mul_add,mul_one,mul_ite,mul_zero,sum_add_distrib,coins.mass,success]
  · simp [yes]

include v h coins

/-- Mean number of available words. Coin biases on unused flags are immaterial. -/
theorem bell_mean :
    (∑ t, ∑ c, p t c * ((bellSlots e U σ t.2 c).card : ℝ)) =
      q^6 * ∑ i ∈ representatives e U, (1 + if σ i = i then 0 else γ (e.symm i).2) := by
  simp_rw [T.bell_count e U γ p coins σ,mul_sum]
  rw [sum_comm,representatives,sum_image e.injective.injOn]
  refine sum_congr rfl fun i hi => ?_
  have hr : e i ∈ representatives e U := mem_image_of_mem e hi
  have hit : (∑ w : Flags n, if e i ∈ checks (representatives e U) w then T.flagMass w else 0) =
      q^6 := by
    simpa only [empty_sdiff,prod_empty,mul_one] using T.check_miss v h (e i) hr ∅ ∅
  rw [Fintype.sum_prod_type,Equiv.symm_apply_apply]
  let cost := 1 + if σ (e i) = e i then 0 else γ i.2
  calc
    _ = ∑ d, T.base d * ((∑ w : Flags n, if e i ∈ checks (representatives e U) w
        then T.flagMass w else 0) * cost) := by
      refine sum_congr rfl fun d _ => ?_
      rw [sum_mul,mul_sum]
      refine sum_congr rfl fun w _ => ?_
      change T.base d * T.flagMass w *
        (if e i ∈ checks (representatives e U) w then cost else 0) = _
      by_cases yes : e i ∈ checks (representatives e U) w <;> simp [yes,mul_assoc]
    _ = _ := by rw [hit,← sum_mul,v.one,one_mul]

/-- Bound the entropy of the pair of fresh strings given the public flags.
Only the support of the conditional laws enters the bound. -/
theorem bell_fresh (F : Noncomputability.Sampling.Nomination.Trial D n → Coins m k → Strings m k b → ℝ)
    (nn : ∀ t c x, 0 ≤ F t c x) (one : ∀ t c, ∑ x, F t c x = 1)
    (zero : ∀ t c x, F t c x ≠ 0 → ∀ j ∉ bellSlots e U σ t.2 c, x j = 0) :
    (∑ t, ∑ c, p t c * bits (F t c)) ≤
      (b:ℝ)*q^6 * ∑ i ∈ representatives e U, (1 + if σ i = i then 0 else γ (e.symm i).2) := by
  rw [mul_assoc,← T.bell_mean v e U h γ p coins σ,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_left_comm (b:ℝ)]
  exact mul_le_mul_of_nonneg_left (bell_bits _ _ (nn t c) (one t c) (zero t c))
    (coins.nonnegative t c)

end Test
end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellSymbols -/
section
/-! # The Bell estimate for copied symbols at refined public flags -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

variable {Ω : Type} [Fintype Ω] (a : Ω → ℝ) (w : Ω → Flags r.n) (c : Ω → Coins m k)
    (dist : r.Public a w c)
include dist

/-- Sum out the coins and the private trial. -/
theorem public_flags (f : Flags r.n → ℝ) :
    (∑ i, a i * f (w i)) = ∑ z, r.T.flagMass z * f z := by
  letI := r.fd
  have eq := dist (fun z _ => f z)
  rw [eq]
  simp_rw [← sum_mul,r.coins.mass]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ d, r.T.base d * ∑ z, r.T.flagMass z * f z := by
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_assoc]
      rfl
    _ = _ := by rw [← sum_mul,r.valid.one,one_mul]

/-- The mean allowance depends only on the single-coin biases. -/
theorem public_slots :
    (∑ i, a i * ((r.slots (w i) (c i)).card : ℝ)) =
      (p^5)^6 * ∑ i ∈ r.S, (1 + if r.π i = i then 0 else r.γ (r.e.symm i).2) := by
  letI := r.fd
  exact (dist (fun z t => ((r.slots z t).card : ℝ))).trans
    (r.T.bell_mean r.valid r.e r.V r.checked r.γ r.P r.coins r.π)

/-- No independence between the hash tables and the detailed public
flags is required. At each coarse flag use a table maximizing the entropy. -/
theorem symbol_bound [Nonempty Ω] (nn : ∀ i, 0 ≤ a i) (h : Ω → Tables b r.n)
    (even : 2 ∣ b) (scale : (b:ℝ)*p^40 = 2) (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    (∑ i, a i * (copyBits (r.record (w i) (h i)) + b * ((r.slots (w i) (c i)).card : ℝ))) ≤
      (m+1:ℝ) * (b * (initialWidth k p - deletionMean k p - F) + 2*k*(Δ:ℝ)^4) := by
  have chooseTable (z : Flags r.n) : ∃ j, ∀ i,
      copyBits (r.record z (h i)) ≤ copyBits (r.record z (h j)) := by
    obtain ⟨j,_,maximal⟩ := exists_max_image univ
      (fun i => copyBits (r.record z (h i))) univ_nonempty
    exact ⟨j,fun i => maximal i (mem_univ _)⟩
  choose j hj using chooseTable
  have le : (∑ i, a i * copyBits (r.record (w i) (h i))) ≤ r.T.copyMean r.S r.π (h ∘ j) := by
    refine (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
      (hj (w i) i) (nn i))).trans_eq ?_
    exact r.public_flags a w c dist (fun z => copyBits (r.record z (h (j z))))
  simp only [mul_add,sum_add_distrib]
  simp only [show ∀ u v : ℝ, u * (b*v) = b*(u*v) from fun _ _ => mul_left_comm _ _ _]
  rw [← mul_sum,r.public_slots a w c dist,← mul_assoc]
  refine (add_le_add_left le _).trans ((r.after_checks even (h ∘ j)).trans ?_)
  have len : r.n = (m+1)*k := by
    simpa [Repair.Port,PermutationTest.Site,Fintype.card_prod] using (Fintype.card_congr r.e).symm
  have loss := mul_le_mul_of_nonneg_left (r.identity_loss small) (Nat.cast_nonneg (α := ℝ) b)
  have tail : (b:ℝ) * (r.n * (Δ:ℝ)^4 * p^40) = (m+1:ℝ) * (2*k*(Δ:ℝ)^4) := by
    rw [len,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← scale]
    ring
  linarith only [loss,tail]

end BellPlan

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellBlock -/
section
/-! # The entropy estimate (16) from conditional register identities -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Use subadditivity to isolate the spectator and the fresh strings.
The two strings can be correlated with all the remaining outputs. -/
theorem BellBranch.upper {m k b n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    {f : Rows b n → Y} {s : Finset (Slot m k)} {t : ℝ} (d : BellBranch f s t) :
    t ≤ d.rest + (copyBits f + b * (s.card : ℝ)) := by
  letI := d.fa
  letI := d.fb
  letI := d.fc
  letI := d.db
  letI := d.dc
  have first := d.joint.mutualInformation_nonneg
  have second := d.joint.marginalB.mutualInformation_nonneg
  unfold QIT.mutualInformation at first second
  have dim := QIT.State.vonNeumann_le_log_card d.joint.marginalA
  have fresh : d.joint.marginalB.marginalA.vonNeumann = bits d.μ :=
    QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ d.μ d.fresh
  have cost := bell_bits s d.μ d.nn d.mass d.support
  have kept := report_side (fun _ : Rows b n => (Fintype.card (Rows b n) : ℝ)⁻¹)
    (fun _ => by positivity) f d.R d.constant d.joint.marginalB.marginalB d.blocks
  unfold rest copyBits
  linarith only [first,second,dim,fresh,cost,kept,d.entropy]

/-- Equation (16), including all public flags before replacement.
There is no threshold on the blocklength. -/
theorem BellBlock.upper {m k Δ b : ℕ} {p u F S₀ : ℝ} (d : BellBlock m k Δ b p u F S₀)
    (even : 2 ∣ b) (scale : (b:ℝ)*p^40 = 2) :
    S₀ ≤ (m+1:ℝ) * (u - b * (deletionMean k p + F) + 2*k*(Δ:ℝ)^4) := by
  letI := d.fo
  letI := d.de
  letI := d.no
  letI := d.fz
  letI := d.dz
  let a (i) : ℝ := d.E.probs i
  have nn (i) : 0 ≤ a i := (d.E.probs i).property
  have bound := d.r.symbol_bound a d.w d.c d.law nn d.h even scale d.small
  have point := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (d.state i).upper (nn i)
  simp only [mul_add,sum_add_distrib] at bound point
  rw [d.entropy,QIT.cqState_vonNeumann]
  have start := d.preliminary
  unfold bits at start
  dsimp only [a] at bound point
  linarith only [point,bound,start]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellWordPlan -/
section
/-! # Equation (16) from the public draws and the uniform word output -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

/-- The preliminary identity follows from the projected law of the original
coins and the conditional balance for each public outcome. -/
theorem word_preliminary {Ω : Type} [Fintype Ω] (q : Ω → ℝ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (project : law q (fun i => (a i).draw) = BellDraw.mass up act sw)
    (u : ℝ) (value : bits q + preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (D : Ω → Residual b r.n)
    (visible : ∀ i, Function.FactorsThrough (D i) (r.record (a i).flag (a i).table))
    (budget : ∀ i, r.balance (a i) (D i))
    (side : ∀ i, Rows b r.n → QIT.State (BellDraw.Side r.π (a i).draw))
    (even : 2 ∣ b) :
    ∃ d : ∀ i, BellBranch (r.record (a i).flag (a i).table) (r.slots (a i).flag (c i))
        (r.wordCost (a i) (c i) (D i) (side i)),
      bits q + (∑ i, q i * (d i).rest) = (m+1:ℝ) * (u - b * initialWidth k p) := by
  obtain ⟨d, first, switched, base, full⟩ :=
    BellDraw.before_flags up act sw q (fun i => (a i).draw) project r.π
  have one (i : Ω) :
      ∃ e : BellBranch (r.record (a i).flag (a i).table) (r.slots (a i).flag (c i))
          (r.wordCost (a i) (c i) (D i) (side i)),
        e.rest + copyBits (copyReports r.π (d.first i) (initialSecond (d.S i)) (a i).table)
          = d.base b i := by
    obtain ⟨e, rest⟩ := word_branch (BellDraw.Aux r.π (a i).draw)
      (r.record (a i).flag (a i).table) (r.live (a i).flag (c i)) (D i) (side i)
      (r.slots (a i).flag (c i)) (r.live_subset _ _) (visible i)
      (r.wordCost (a i) (c i) (D i) (side i)) (by rw [wordCost, sub_add_cancel])
    refine ⟨e, ?_⟩
    rw [rest, funext (first i), switched, base]
    exact budget i
  choose states cost using one
  exact ⟨states, d.preliminary even r.e (fun i => (a i).table)
    (fun i => (states i).rest) cost u (by rw [full]; exact value)⟩

/-- Equation (16) for the explicit mixture of word outputs, with the
independent auxiliary words discounted. -/
theorem word_upper {Ω : Type} [Fintype Ω] [Nonempty Ω] (q : Ω → ℝ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (project : law q (fun i => (a i).draw) = BellDraw.mass up act sw)
    (u : ℝ) (value : bits q + preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (D : Ω → Residual b r.n)
    (visible : ∀ i, Function.FactorsThrough (D i) (r.record (a i).flag (a i).table))
    (budget : ∀ i, r.balance (a i) (D i))
    (side : ∀ i, Rows b r.n → QIT.State (BellDraw.Side r.π (a i).draw))
    (nn : ∀ i, 0 ≤ q i) (publicLaw : r.Public q (fun i => (a i).flag) c)
    (even : 2 ∣ b) (scale : (b:ℝ)*p^40 = 2) (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    bits q + (∑ i, q i * r.wordCost (a i) (c i) (D i) (side i)) ≤
      (m+1:ℝ) * (u - b * (deletionMean k p + F) + 2*k*(Δ:ℝ)^4) := by
  obtain ⟨d, start⟩ :=
    r.word_preliminary q up act sw a c project u value D visible budget side even
  have bound := r.symbol_bound q (fun i => (a i).flag) c publicLaw nn
    (fun i => (a i).table) even scale small
  have point := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (d i).upper (nn i)
  simp only [mul_add, sum_add_distrib] at bound point
  linarith only [point, bound, start]

private theorem transport {Y : Type} [Fintype Y] [DecidableEq Y]
    {n : ℕ} {g : Rows b n → Y} {s : Finset (Slot m k)} {t t' : ℝ}
    (e : BellBranch g s t) (eq : t' = t) :
    ∃ d : BellBranch g s t', d.rest = e.rest := by
  subst t'
  exact ⟨e, rfl⟩

/-- An ensemble with the computed branch entropies supplies the entire
Bell block used by the capacity reduction. -/
theorem word_block {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Z] [DecidableEq Z]
    (E : QIT.Ensemble Ω Z)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (project : law (fun i => (E.probs i : ℝ)) (fun i => (a i).draw) = BellDraw.mass up act sw)
    (publicLaw : r.Public (fun i => (E.probs i : ℝ)) (fun i => (a i).flag) c)
    (u : ℝ) (value : bits (fun i => (E.probs i : ℝ)) + preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (D : Ω → Residual b r.n)
    (visible : ∀ i, Function.FactorsThrough (D i) (r.record (a i).flag (a i).table))
    (budget : ∀ i, r.balance (a i) (D i))
    (side : ∀ i, Rows b r.n → QIT.State (BellDraw.Side r.π (a i).draw))
    (entropy : ∀ i, (E.states i).vonNeumann = r.wordCost (a i) (c i) (D i) (side i))
    (even : 2 ∣ b) (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    Nonempty (BellBlock m k Δ b p u F E.cqState.vonNeumann) := by
  obtain ⟨d, start⟩ := r.word_preliminary (fun i => (E.probs i : ℝ))
    up act sw a c project u value D visible budget side even
  choose states equal using fun i => transport (d i) (entropy i)
  refine ⟨{ r := r, small := small, Ω := Ω, Z := Z, E := E
            w := fun i => (a i).flag
            c := c
            h := fun i => (a i).table
            law := publicLaw
            state := states
            preliminary := ?_
            entropy := rfl }⟩
  simp_rw [equal]
  exact start

end BellPlan

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PairUnique -/
section
/-! # Uniqueness of the Bell residual states -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli Sampling Switching Finset
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

private theorem unweight {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A]
    {ρ τ : QIT.State A}
    (h : (Fintype.card X : ℝ)⁻¹ • ρ.matrix = (Fintype.card X : ℝ)⁻¹ • τ.matrix) :
    ρ = τ := by
  have e := congrArg (fun M : QIT.CMatrix A => (Fintype.card X : ℝ) • M) h
  have pos : (Fintype.card X : ℝ) ≠ 0 := by positivity
  apply QIT.State.ext
  simpa only [smul_smul, mul_inv_cancel₀ pos, one_smul] using e

private theorem one_record {X Z A : Type} [Fintype X] [DecidableEq X] [DecidableEq Z]
    (g : X → Z) (y : X) (M : Matrix A A ℂ) :
    (∑ x, if (g x, x) = (g y, y) then M else 0) = M := by
  rw [sum_eq_single y]
  · exact if_pos rfl
  · exact fun x _ ne => if_neg fun h => ne (congrArg Prod.snd h)
  · exact fun h => (h (mem_univ y)).elim

/-- On an activated switched pair the second label still singles out the
word, even when its first report is a many-to-one hash. -/
theorem pair_unique {b : ℕ} {L : Fin 5 → Change (V b)} {w : Fin 56 → Change (V b)}
    {U V' : Mask.Dual (widths b) → unitary (Register (total b) 1)}
    {Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1)}
    {Ψ : Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2))}
    {χ : QIT.State (Rows (total b) 1)} {h : Hash b}
    {S : Finset Site} {R : Mask.Flag (widths b)} {r : Option Bool} {s : Bool}
    {T₁ T₂ : Word b → QIT.State (Mask.PairRows (total b) 1)}
    (H : PairResidual L w U V' Φ Ψ χ h S R r s T₁)
    (K : PairResidual L w U V' Φ Ψ χ h S R r s T₂) :
    T₁ = T₂ := by
  funext y
  cases r with
  | none =>
    cases s <;> simp only [PairResidual] at H K
    · exact (H y).trans (K y).symm
    · have eq := (H.1 y y).symm.trans (K.1 y y)
      simp only [↓reduceIte] at eq
      exact unweight (X := Word b) eq
  | some t =>
    cases s <;> simp only [PairResidual] at H K
    · exact (H.1 y).trans (K.1 y).symm
    · obtain ⟨η, hη, outη⟩ := H
      obtain ⟨τ, hτ, outτ⟩ := K
      let i := (Pivot.readWord (some t) h y, y)
      have eq := (outη i i).symm.trans (outτ i i)
      simp only [i, ↓reduceIte, one_record] at eq
      have same : η = τ := unweight (X := Word b) eq
      rw [hη y, hτ y, same]

end Noncomputability.Graph
end


