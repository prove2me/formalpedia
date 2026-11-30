-- Prove2me | Definitions.hex_3a.hex_0b.Def_B66P0404
-- name    : B66P0404
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:30:24.637769+00:00
-- url     : https://prove2.me/theorems/3a0b3d80-d19e-5cb8-acba-190b16c1f16f
-- title:
--   Effective diagonal tables and a length-preserving family of designated inputs
-- statement:
--   Decoders receive the actual binary input and the encoded advice, not just a position index. The stage search and the unary membership predicate are explicit terminating functions of the evaluator. On x the query length is |x|² plus the number of ones modulo |x|.
-- source:
--   Formalized research result, inventory entry P04-04.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic

namespace UnaryDiagonal

/-- Evaluator for the effective family of clocked binary decoders. -/
abbrev DecoderFamily := ℕ → ℕ → List Bool → Bool

/-- A length-`n` binary table. -/
abbrev Table (n : ℕ) := Fin n → Bool

/-- A designated n-bit input; its number of ones is j when j<n. -/
def word (n j : ℕ) := List.replicate j true ++ List.replicate (n-j) false
def code : List Bool → ℕ
  | [] => 1
  | b::bs => 2*code bs + b.toNat

/-- Advice words of lengths at most `n / 2` can be coded by this many
    integers (using a length-delimited binary code). -/
def adviceCodes (n : ℕ) : ℕ := 2 ^ (n / 2 + 1)

/-- The output table of decoder `m` with advice code `a`, on the `n`
    designated inputs. -/
def decoderTable (D : DecoderFamily) (n m a : ℕ) : Table n :=
  fun j => D m a (word n j.val)

/-- Tables proposed by the first `n` decoders, with advice code in range. -/
noncomputable def proposals (D : DecoderFamily) (n : ℕ) : Finset (Table n) := by
  classical
  exact Finset.univ.image fun p : Fin n × Fin (adviceCodes n) =>
    decoderTable D n p.1.val p.2.val

/-- The `j`th unary address at stage `n`, represented by its length. -/
def address (n j : ℕ) : ℕ := n * n + j

/-- The finite counting bound on all proposed tables. -/
theorem proposals_card_le (D : DecoderFamily) (n : ℕ) :
    (proposals D n).card ≤ n * adviceCodes n := by
  classical
  unfold proposals
  calc
    (Finset.univ.image fun p : Fin n × Fin (adviceCodes n) =>
        decoderTable D n p.1.val p.2.val).card ≤ Finset.univ.card := Finset.card_image_le
    _ = n * adviceCodes n := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Whenever the counting bound is strict, there is a finite-table diagonal
    choice avoiding every one of the first `n` decoders and every advice
    code in the prescribed range. -/
theorem exists_avoiding_table (D : DecoderFamily) (n : ℕ)
    (hcount : n * adviceCodes n < 2 ^ n) :
    ∃ t : Table n, ∀ m < n, ∀ a < adviceCodes n,
      t ≠ decoderTable D n m a := by
  classical
  have hcard : (proposals D n).card < Fintype.card (Table n) := by
    have htable : Fintype.card (Table n) = 2 ^ n := by
      simp [Table, Fintype.card_pi]
    rw [htable]
    exact (proposals_card_le D n).trans_lt (by simpa [adviceCodes] using hcount)
  obtain ⟨t, _, ht⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (s := proposals D n) (t := Finset.univ) hcard
  refine ⟨t, ?_⟩
  intro m hm a ha heq
  apply ht
  rw [proposals, Finset.mem_image]
  refine ⟨⟨⟨m, hm⟩, ⟨a, ha⟩⟩, Finset.mem_univ _, ?_⟩
  exact heq.symm

/-- Singleton unary addresses for distinct stages never collide. -/
theorem address_injective (n j m k : ℕ) (hj : j < n) (hk : k < m)
    (h : address n j = address m k) : n = m ∧ j = k := by
  rcases le_total n m with hnm | hmn
  · by_cases hEq : n = m
    · subst m
      constructor
      · rfl
      · simp [address] at h
        omega
    · have hlt : n < m := lt_of_le_of_ne hnm hEq
      have hnext : n + 1 ≤ m := Nat.succ_le_of_lt hlt
      have hgap : n * n + n ≤ m * m := by
        calc
          n * n + n = n * (n + 1) := by rw [Nat.mul_succ]
          _ = (n + 1) * n := by rw [Nat.mul_comm]
          _ ≤ (n + 1) * (n + 1) :=
            Nat.mul_le_mul_left (n + 1) (Nat.le_succ n)
          _ ≤ m * m := Nat.mul_le_mul hnext hnext
      simp only [address] at h
      omega
  · by_cases hEq : n = m
    · subst m
      constructor
      · rfl
      · simp [address] at h
        omega
    · have hlt : m < n := lt_of_le_of_ne hmn (Ne.symm hEq)
      have hnext : m + 1 ≤ n := Nat.succ_le_of_lt hlt
      have hgap : m * m + m ≤ n * n := by
        calc
          m * m + m = m * (m + 1) := by rw [Nat.mul_succ]
          _ = (m + 1) * m := by rw [Nat.mul_comm]
          _ ≤ (m + 1) * (m + 1) :=
            Nat.mul_le_mul_left (m + 1) (Nat.le_succ m)
          _ ≤ n * n := Nat.mul_le_mul hnext hnext
      simp only [address] at h
      omega

/-- Explicit bounded enumeration: unlike a choice from a nonempty set, these
    definitions compute a tally answer from a total decoder evaluator. -/
def tables : (n : ℕ) → List (Table n)
  | 0 => [fun _ => false]
  | n+1 => (tables n).map (Fin.cons false) ++ (tables n).map (Fin.cons true)
def fresh (D : DecoderFamily) (n : ℕ) (t : Table n) : Bool :=
  (List.range n).all fun m => (List.range (adviceCodes n)).all fun a =>
    (List.finRange n).any fun j => t j != decoderTable D n m a j
def chosen (D : DecoderFamily) (n : ℕ) : Table n :=
  ((tables n).find? (fresh D n)).getD (fun _ => false)
def tally (D : DecoderFamily) (L : ℕ) : Bool :=
  (List.range (L+1)).any fun n => (List.finRange n).any fun j =>
    decide (address n j.val = L) && chosen D n j
def request (x : List Bool) := address x.length (x.count true % x.length)
def language (D : DecoderFamily) (x : List Bool) := tally D (request x)

end UnaryDiagonal


