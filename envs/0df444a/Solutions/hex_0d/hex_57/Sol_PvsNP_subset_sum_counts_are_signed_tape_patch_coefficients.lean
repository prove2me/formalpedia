-- Prove2me | solution 1 for PvsNP.subset_sum_counts_are_signed_tape_patch_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:48.820864+00:00
-- url     : https://prove2.me/submissions/69cc9165-da69-4947-a896-00b63228953f

import Mathlib

set_option autoImplicit false

namespace PvsNP.AdditivePhasePatches

open LaurentPolynomial

variable {R : Type*} [CommSemiring R]

def displacement (word : List (ℤ × R)) : ℤ := (word.map Prod.fst).sum

/-- The patch coefficient at an address is the net addition performed there
relative to the head at entry. A record adds first and then moves. -/
noncomputable def patch : List (ℤ × R) → LaurentPolynomial R
  | [] => 0
  | a :: word => C a.2 + T a.1 * patch word

theorem patch_fold (word : List (ℤ × R)) :
    patch word = word.foldr (fun a p => C a.2 + T a.1 * p) 0 := by
  induction word with
  | nil => rfl
  | cons a word ih => simp only [patch, List.foldr_cons, ih]

def tapeStep (s : ℤ × (ℤ → R)) (a : ℤ × R) : ℤ × (ℤ → R) :=
  (s.1 + a.1, fun address => s.2 address + if address = s.1 then a.2 else 0)

theorem coeff_shift (p : LaurentPolynomial R) (shift address : ℤ) :
    (T shift * p).coeff address = p.coeff (address - shift) := by
  unfold T
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (address - shift) (by intro x _; omega),
    one_mul]

omit [CommSemiring R] in
theorem displacement_append (u v : List (ℤ × R)) :
    displacement (u ++ v) = displacement u + displacement v := by
  simp [displacement]

theorem patch_append (u v : List (ℤ × R)) :
    patch (u ++ v) = patch u + T (displacement u) * patch v := by
  induction u with
  | nil => simp [patch, displacement]
  | cons a u ih =>
      simp only [List.cons_append, patch, ih, mul_add, ← mul_assoc, ← T_add,
        displacement, List.map_cons, List.sum_cons, add_assoc]

/-- One coefficient gives the exact net addition at any signed address.
The base store may be arbitrary and need not have finite support. -/
theorem exact_endpoint (word : List (ℤ × R)) (start : ℤ) (store : ℤ → R) :
    word.foldl tapeStep (start, store) =
      (start + displacement word, fun address => store address + (patch word).coeff (address - start)) := by
  induction word generalizing start store with
  | nil => simp [patch, displacement, AddMonoidAlgebra.coeff_zero]
  | cons a word ih =>
      simp only [List.foldl_cons, tapeStep, ih, displacement, List.map_cons, List.sum_cons]
      congr 1
      · omega
      · funext address
        simp only [patch, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, C_apply, coeff_shift, add_assoc]
        congr 1
        have atHead : address - start = 0 ↔ address = start := by omega
        rw [show address - (start + a.1) = address - start - a.1 by omega]
        simp only [atHead]

/-- When two phases start at the same head and store, their full end tapes
agree exactly when both their displacements and their patches agree. -/
theorem equal_endpoints_iff {S : Type*} [CommRing S] (u v : List (ℤ × S))
    (start : ℤ) (store : ℤ → S) :
    u.foldl tapeStep (start, store) = v.foldl tapeStep (start, store) ↔
      displacement u = displacement v ∧ patch u = patch v := by
  rw [exact_endpoint, exact_endpoint]
  constructor
  · intro same
    have head := congrArg Prod.fst same
    have content := congrArg Prod.snd same
    refine ⟨add_left_cancel head, LaurentPolynomial.ext ?_⟩
    intro i
    have atI := congrFun content (i + start)
    change store (i + start) + (patch u).coeff (i + start - start) =
      store (i + start) + (patch v).coeff (i + start - start) at atI
    simpa only [add_sub_cancel_right] using add_left_cancel atI
  · rintro ⟨head, content⟩
    rw [head, content]

theorem fingerprint_append {K : Type*} [CommSemiring K] (f : R →+* K) (point : Kˣ)
    (u v : List (ℤ × R)) :
    eval₂ f point (patch (u ++ v)) =
      eval₂ f point (patch u) + ((point ^ displacement u).val) * eval₂ f point (patch v) := by
  simp only [patch_append, map_add, map_mul, eval₂_T]

/-- A zero-displacement walk can place one unit addition at each indexed
subset sum. Move records of arbitrary size here can be represented by
doubling strings of native unit moves. -/
def subsetWalk : List ℤ → List (ℤ × R)
  | [] => [(0, 1)]
  | w :: rest => subsetWalk rest ++ [(w, 0)] ++ subsetWalk rest ++ [(-w, 0)]

def subsetSums : List ℤ → List ℤ
  | [] => [0]
  | w :: rest => subsetSums rest ++ (subsetSums rest).map (fun s => w + s)

omit [CommSemiring R] in
@[simp] theorem displacement_nil : displacement ([] : List (ℤ × R)) = 0 := rfl

omit [CommSemiring R] in
@[simp] theorem displacement_cons (a : ℤ × R) (l : List (ℤ × R)) :
    displacement (a :: l) = a.1 + displacement l := rfl

omit [CommSemiring R] in
@[simp] theorem displacement_single (a : ℤ × R) : displacement [a] = a.1 := by simp [displacement]

@[simp] theorem patch_single (a : ℤ × R) : patch [a] = C a.2 := by simp [patch]

theorem subset_walk_displacement (weights : List ℤ) :
    displacement (subsetWalk (R := R) weights) = 0 := by
  induction weights with
  | nil => simp [subsetWalk, displacement]
  | cons w rest ih =>
      simp [subsetWalk, displacement_append, ih]

theorem subset_patch_recurrence (w : ℤ) (rest : List ℤ) :
    patch (subsetWalk (R := R) (w :: rest)) =
      patch (subsetWalk (R := R) rest) + T w * patch (subsetWalk (R := R) rest) := by
  simp [subsetWalk, patch, patch_append, subset_walk_displacement]

theorem count_shifted (w a : ℤ) (l : List ℤ) :
    (l.map (fun z => w + z)).count a = l.count (a - w) := by
  induction l with
  | nil => simp
  | cons b l ih =>
      simp only [List.map_cons, List.count_cons, ih]
      have eq : w + b = a ↔ b = a - w := by omega
      simp [eq]

/-- The number of visits with additions is counted with multiplicity, even
when different choices give the same sum. -/
theorem subset_coefficient {S : Type*} [CommSemiring S] (weights : List ℤ) (address : ℤ) :
    (patch (subsetWalk (R := S) weights)).coeff address = ((subsetSums weights).count address : S) := by
  induction weights generalizing address with
  | nil =>
      simp only [subsetWalk, subsetSums, patch_single, C_apply]
      by_cases h : address = 0
      · subst address
        simp
      · have reverse : (0 : ℤ) ≠ address := Ne.symm h
        simp [h, reverse]
  | cons w rest ih =>
      simp only [subset_patch_recurrence, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_shift, ih, subsetSums,
        List.count_append, count_shifted, Nat.cast_add]

/-- Coefficients may be aggregated by a coarser address map. In particular
casting to a finite cyclic group sums each address residue bucket. -/
theorem aggregate_coeff {M : Type*} [AddMonoid M] [DecidableEq M]
    (addressMap : ℤ →+ M) (p : LaurentPolynomial R) (address : ℤ) :
    (AddMonoidAlgebra.mapDomainRingHom R addressMap p).coeff (addressMap address) =
      ∑ a ∈ p.coeff.support with addressMap a = addressMap address, p.coeff a :=
  Finsupp.mapDomain_apply_eq_sum addressMap p.coeff

/-- Fixed-modulus residue sums can instead be evaluated by deterministic
cyclic shifts and vector additions at each concatenation. -/
theorem aggregate_append {M : Type*} [AddMonoid M]
    (addressMap : ℤ →+ M) (u v : List (ℤ × R)) :
    AddMonoidAlgebra.mapDomainRingHom R addressMap (patch (u ++ v)) =
      AddMonoidAlgebra.mapDomainRingHom R addressMap (patch u) +
        AddMonoidAlgebra.single (addressMap (displacement u)) 1 *
          AddMonoidAlgebra.mapDomainRingHom R addressMap (patch v) := by
  rw [patch_append, map_add, map_mul]
  simp only [T, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

end PvsNP.AdditivePhasePatches

theorem solution {R : Type} [CommSemiring R] (weights : List ℤ) (address : ℤ) :
    let walk := weights.foldr (fun w (rest : List (ℤ × R)) =>
      rest ++ [(w, 0)] ++ rest ++ [(-w, 0)]) [(0, 1)]
    let sums := weights.foldr (fun w (rest : List ℤ) => rest ++ rest.map (fun z => w + z)) [0]
    let patch := walk.foldr (fun a p => LaurentPolynomial.C a.2 + LaurentPolynomial.T a.1 * p) 0
    patch.coeff address = (sums.count address : R) := by
  have walk : PvsNP.AdditivePhasePatches.subsetWalk (R := R) weights =
      weights.foldr (fun w (rest : List (ℤ × R)) => rest ++ [(w, 0)] ++ rest ++ [(-w, 0)]) [(0, 1)] := by
    induction weights with
    | nil => rfl
    | cons w tail ih =>
      simp only [PvsNP.AdditivePhasePatches.subsetWalk, List.foldr_cons, ← ih]
  have sums : PvsNP.AdditivePhasePatches.subsetSums weights =
      weights.foldr (fun w (rest : List ℤ) => rest ++ rest.map (fun z => w + z)) [0] := by
    clear walk
    induction weights with
    | nil => rfl
    | cons w tail ih =>
      simp only [PvsNP.AdditivePhasePatches.subsetSums, List.foldr_cons, ← ih]
  simpa only [PvsNP.AdditivePhasePatches.patch_fold, walk, sums]
    using PvsNP.AdditivePhasePatches.subset_coefficient (S := R) weights address
