-- Prove2me | Definitions.hex_1e.hex_71.Def_SQChunk074kn
-- name    : SQChunk074kn
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:30:26.165796+00:00
-- url     : https://prove2.me/theorems/1e71f3e6-6fb5-5629-8855-30dc17a96f27
-- title:
--   SQChunk074kn
-- statement:
--   SQChunk074kn is the next chunk in the OAI square-exponent matrix development after the finer recut pieces SQChunk074na and SQChunk074nb of the burned chunk SQChunk074km, importing only the published server predecessor Def_SQChunk074nb. It carries block 25, the validation and permutation ranges for a batch of wire-saving gadgets, verbatim from the keeper body modulo envelope; only the import line is repointed from the burned Def_SQChunk074km to Def_SQChunk074nb. $$\mathrm{SQChunk074kn}$$ Formalization Note: Definitions-chunk submission; predecessor Def_SQChunk074nb PUBLISHED run470 (job ee606d87, 2nd poll, server sha 3ebe9869); per corrected map in report-sq074kmrecut.md, kn L1 corrected km to nb; FULL expanded guard scan ZERO including comments, maxHeartbeats absent; gate470 own olean-deleted rebuild EXIT0 Built 6.4s wall 9s pinned v4.33.1 shared-cache squareexp sandbox, FULL64 recomputed fresh. Burned km 5546e2dc (job 238316df ERROR) never reposted.

import Definitions.hex_a3.hex_ae.Def_SQChunk074nb

set_option autoImplicit false

/-! # Validation and permutation ranges for a batch of wire-saving gadgets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)

local notation "a" => (T.scheme.h - r)
local notation "C" => degreeBound S T Δ
local notation "Y" => next P S T z h.vpos Δ R a
local notation "n" => (T.scheme.h - a)
local notation "j" => (T.scheme.m + T.scheme.d)
local notation "q" => (T.scheme.m + (T.scheme.d + 1) * n)
local notation "cost" => ((R.load : ℝ) * S.z)

def scale (Δ : ℕ) := 3 + arity P S T z h.vpos Δ R r + 2 * 2 ^ (2 * w) * (4 * w)

def tables (Δ : ℕ) (gate : Table F) :=
  insert gate (insert (Snapshot.sweepTable (next P S T z h.vpos Δ R a))
    (insert (T.markTable a (b P)) (T.keys a (b P) (k Δ) cost Δ (degreeBound S T Δ))))

abbrev allowed (Δ : ℕ) (gate : Table F) := Allowed F w ∪ (tables h Δ gate : Set (Table F))

theorem three : 3 ≤ scale h Δ := (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem fits : arity P S T z h.vpos Δ R r ≤ scale h Δ :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

variable (gate : Table F) (hk : 2 ^ (k Δ) ≤ K) (hd : d + 1 ≤ K)

include hk hd in
theorem access (v : ℕ) : Access F (scale h Δ) (allowed h Δ gate) j v (accessCost j v) ∧
    Access F (scale h Δ) (allowed h Δ gate) q v (accessCost q v) := by
  have hh : q ≤ 2 * w := by
    refine le_trans ?_ h.upper
    exact Nat.add_le_add_left (Nat.mul_le_mul ((Nat.add_le_add_right h.degree 1).trans hd)
      ((Nat.sub_le ..).trans (h.height.trans (Nat.le_add_right ..)))) _
  have hpos := (positive Δ).trans (enough h hk)
  have hj : j ≤ q := Nat.add_le_add_left
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)) _
  have hw : 0 < w := by
    have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hpos) (Nat.le_add_left ..)
    omega
  have read (i : ℕ) (hl : w ≤ i) (hr : i ≤ 2 * w) :
      Access F (scale h Δ) (allowed h Δ gate) i v (accessCost i v) := by
    have size : 2 * 2 ^ i * (4 * w) ≤ scale h Δ := by
      refine le_trans ?_ (Nat.le_add_left ..)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
    exact (exchange F v hw hl hr size).widen le_rfl (fun _ ht => Or.inl (sort_allowed ht))
  exact ⟨read _ (h.lower.trans (Nat.le_add_right ..)) (hj.trans hh), read _ (h.lower.trans (Nat.le_add_right ..)) hh⟩

variable (s : ∀ t : (frame S T (P.b * z) Δ R).state, Poll h t)

def start (i : (frame S T (P.b * z) Δ R).state) (l : (T.Candidate a (b P)).obj) : (Mid P S T Δ r).obj :=
  T.start P a (Nat.sub_le ..) (b P) (k Δ) cost Δ C (Trail.format T.scheme S.h S.d S.e) (i.val.code, l)

include hk hd in
theorem first : Assembly.Computes F (scale h Δ) (allowed h Δ gate) (In P S T r) (Mid P S T Δ r)
    (fun t : (frame S T (P.b * z) Δ R).state × (T.Candidate a (b P)).obj => (t.1.val.code, t.2))
    (fun t => start (P := P) (r := r) t.1 t.2)
    (fun t => if (((s t.1).selector (choices P)).read t.2).isSome then 1 else 0)
    (firstCost P S T Δ r) := by
  have fit := fits (Δ := Δ) h
  unfold arity at fit
  let X (t : (frame S T (P.b * z) Δ R).state × (T.Candidate a (b P)).obj) : (In P S T r).obj :=
    (t.1.val.code, t.2)
  have allow : (T.keys a (b P) (k Δ) cost Δ C : Set _) ⊆ allowed h Δ gate :=
    fun _ ht => Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)))
  have ar : markWidth P T r ≤ scale h Δ := by omega
  have hp : 4 * P.b ≤ 2 ^ (profile P) := (Nat.le_add_left ..).trans (Nat.lt_two_pow_self.le)
  have all := T.start_net P a (Nat.sub_le ..) (b P) (k Δ) cost Δ C (Trail.format T.scheme S.h S.d S.e)
    (three h) ((positive Δ).trans (enough h hk)) (access h gate hk hd (parcel T r)).2 le_rfl
    (access h gate hk hd (labels T r)).1 le_rfl (by omega) allow ar
    (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))))
    (profile P) (Nat.le_add_right ..) hp X (fun t => t.1.val.encodes.reciprocal)
  obtain ⟨f, hf, he⟩ := all
  refine ⟨f, hf, fun t v => ?_⟩
  refine (he t v).trans ?_
  have hw := (s t.1).valid_eq (choices P) t.2
  change (if start (P := P) (r := r) t.1 t.2 = v then T.valid a (b P) P
    (T.prepared a (Nat.sub_le ..) (b P) (k Δ) cost Δ C (t.1.val.rows, t.2)) else 0) = _
  rw [hw]
  dsimp only
  cases ((s t.1).selector (choices P)).read t.2 <;> rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


