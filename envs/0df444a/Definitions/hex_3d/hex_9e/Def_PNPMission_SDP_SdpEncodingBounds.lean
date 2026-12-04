-- Prove2me | Definitions.hex_3d.hex_9e.Def_PNPMission_SDP_SdpEncodingBounds
-- name    : PNPMission_SDP_SdpEncodingBounds
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:15:06.829074+00:00
-- url     : https://prove2.me/theorems/3d9eb31c-946e-57fb-87d0-d86eab3241cc
-- title:
--   SDP solver work: Sdp Encoding Bounds
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpEncodingBounds.lean`).
--
--   The exact repair has controlled rational and encoded output size.
--   These are output-size bounds, not a polynomial-time machine construction.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpEncodingBounds.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- The exact repair has controlled rational and encoded output size.
These are output-size bounds, not a polynomial-time machine construction. -/
import Definitions.hex_57.hex_62.Def_PNPMission_SDP_SdpSolverPreparation
import Mathlib.Data.Nat.Digits.Lemmas

open PNP.Gadget PNP.Semantics
namespace PNPMission.BHPZLink.SdpRepair

theorem preparedMatrix_entry {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hG : ∀ k, G k k = 1)
    (p q : Fin (3*m)) :
    preparedMatrix Ψ G p q = if canonicalIndex Ψ p = canonicalIndex Ψ q then 1
      else (99999/100000:ℚ)*G (canonicalIndex Ψ p) (canonicalIndex Ψ q) := by
  by_cases h : canonicalIndex Ψ p = canonicalIndex Ψ q
  · simp [preparedMatrix,repairMat,h,hG]
  · norm_num [preparedMatrix,repairMat,h]

theorem rat_mul_num_bound (a b : ℚ) :
    (a*b).num.natAbs ≤ a.num.natAbs*b.num.natAbs := by
  rw [Rat.num_mul]
  simpa only [Int.natAbs_mul] using Int.natAbs_ediv_le_natAbs
    (a.num*b.num) (↑((a.num*b.num).natAbs.gcd (a.den*b.den)))

theorem rat_mul_den_bound (a b : ℚ) : (a*b).den ≤ a.den*b.den := by
  rw [Rat.den_mul]
  exact Nat.div_le_self _ _

theorem preparedMatrix_num_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hG : ∀ k, G k k = 1)
    (p q : Fin (3*m)) :
    (preparedMatrix Ψ G p q).num.natAbs ≤
      100000*(G (canonicalIndex Ψ p) (canonicalIndex Ψ q)).num.natAbs+1 := by
  rw [preparedMatrix_entry Ψ G hG]
  split_ifs with h
  · norm_num
  · have hb := rat_mul_num_bound (99999/100000:ℚ) (G (canonicalIndex Ψ p) (canonicalIndex Ψ q))
    norm_num at hb
    omega

theorem preparedMatrix_den_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hG : ∀ k, G k k = 1)
    (p q : Fin (3*m)) :
    (preparedMatrix Ψ G p q).den ≤
      100000*(G (canonicalIndex Ψ p) (canonicalIndex Ψ q)).den := by
  rw [preparedMatrix_entry Ψ G hG]
  split_ifs with h
  · have hp := (G (canonicalIndex Ψ p) (canonicalIndex Ψ q)).den_pos
    norm_num
    omega
  · have hb := rat_mul_den_bound (99999/100000:ℚ) (G (canonicalIndex Ψ p) (canonicalIndex Ψ q))
    norm_num at hb
    exact hb

theorem digits_small_scale (a b : ℕ) (h : b ≤ 100000*a+1) :
    (Nat.digits 2 b).length ≤ (Nat.digits 2 a).length+17 := by
  have hp : a < 2^(Nat.digits 2 a).length :=
    (Nat.digits_length_le_iff (by norm_num : 1<2) a).mp le_rfl
  apply (Nat.digits_length_le_iff (by norm_num : 1<2) b).mpr
  rw [pow_add]
  norm_num
  have hpow : 0 < 2^(Nat.digits 2 a).length := pow_pos (by norm_num) _
  nlinarith

theorem natBits_length (n : ℕ) :
    (natBits n).length = 2*(Nat.digits 2 n).length+1 := by
  simp [natBits,List.length_flatMap,Nat.mul_comm]

theorem ratBits_length (q : ℚ) :
    (ratBits q).length = 2*(Nat.digits 2 q.num.natAbs).length+
      2*(Nat.digits 2 q.den).length+3 := by
  simp [ratBits,natBits_length]
  omega

/-- Each repaired entry adds at most 68 bits to the corresponding input
entry's exact mission encoding. -/
theorem preparedMatrix_entry_bits {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hG : ∀ k, G k k = 1)
    (p q : Fin (3*m)) :
    (ratBits (preparedMatrix Ψ G p q)).length ≤
      (ratBits (G (canonicalIndex Ψ p) (canonicalIndex Ψ q))).length+68 := by
  have hn := digits_small_scale _ _ (preparedMatrix_num_bound Ψ G hG p q)
  have hd := digits_small_scale _ _ ((preparedMatrix_den_bound Ψ G hG p q).trans (Nat.le_succ _))
  rw [ratBits_length,ratBits_length]
  omega

private theorem flatMap_length_bound {α β : Type} (L : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length*B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    nlinarith

/-- Quadratic matrix-size bound with a constant additive cost per entry.
This does not assert that a weak optimizer exists or runs in polynomial time. -/
theorem preparedMatrix_bits {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hG : ∀ k, G k k = 1) (B : ℕ)
    (hB : ∀ p q, (ratBits (G p q)).length ≤ B) :
    (matBits (preparedMatrix Ψ G)).length ≤ (3*m)^2*(B+68) := by
  have hrow (p : Fin (3*m)) :
      ((List.finRange (3*m)).flatMap (fun q => ratBits (preparedMatrix Ψ G p q))).length ≤
        (3*m)*(B+68) := by
    have h := flatMap_length_bound (List.finRange (3*m))
      (fun q => ratBits (preparedMatrix Ψ G p q)) (B+68) (fun q _ =>
        (preparedMatrix_entry_bits Ψ G hG p q).trans (Nat.add_le_add_right (hB _ _) 68))
    simpa using h
  have h := flatMap_length_bound (List.finRange (3*m))
    (fun p => (List.finRange (3*m)).flatMap (fun q => ratBits (preparedMatrix Ψ G p q)))
    ((3*m)*(B+68)) (fun p _ => hrow p)
  simpa [matBits,pow_two,Nat.mul_assoc] using h

end PNPMission.BHPZLink.SdpRepair


