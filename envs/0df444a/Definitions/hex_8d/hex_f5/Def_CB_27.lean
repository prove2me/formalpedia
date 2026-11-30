-- Prove2me | Definitions.hex_8d.hex_f5.Def_CB_27
-- name    : CB_27
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:24:36.832136+00:00
-- url     : https://prove2.me/theorems/8df59f5c-a21d-556c-83b6-847d3cf58324
-- title:
--   Coordinating Boundaries library, part 27
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.EXACT.Main` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_22`, `Definitions.Def_CB_26`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_f5.hex_33.Def_CB_26

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg.Exact
theorem cand_poly : ComputableInPolyTime (fun x : LInst × ℕ × ℕ => cand x.1 x.2.1 x.2.2)
    (encPair encL (encPair encUnary encNat)) encS := by
  unfold cand
  fun_prop
@[fun_prop]
theorem cand_polyU {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {f t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encL) (hf : ComputableInPolyTime f encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => cand (L x) (f x) (t x)) encIn encS := by
  have ht' : ComputableInPolyTime t encIn encNat := by
    have h := ComputableInPolyTime.unary_to_binary.comp ht
    exact h
  have h := cand_poly.comp (hL.prod (hf.prod ht'))
  exact h
@[fun_prop]
theorem better_poly' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {s t : γ → LSched}
    (hL : ComputableInPolyTime L encIn encL) (hs : ComputableInPolyTime s encIn encS)
    (ht : ComputableInPolyTime t encIn encS) :
    ComputableInPolyTime (fun x => better (L x) (s x) (t x)) encIn encS := by
  have h := better_polytime.comp (hL.prod (hs.prod ht))
  exact h
theorem size_le_self' (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
def sbound (L : LInst) : ℕ := (encL L).length * (2 * (5 * (encL L).length + 7) + 1)
theorem feasB_size (L : LInst) (s : LSched) (h : feasB L s = true) :
    (encS s).length ≤ sbound L := by
  simp only [feasB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, -⟩ := h
  have hL1 : L.2.length ≤ (encL L).length := by
    have a := len_le_enc encT L.2
    have b := enc_le_pair_right encNat (encList encT) L
    change _ ≤ (encPair encNat (encList encT) L).length; omega
  have hL2 : Nat.size L.1 ≤ (encL L).length := by
    have b := enc_le_pair_left encNat (encList encT) L
    rw [len_encNat] at b
    change _ ≤ (encPair encNat (encList encT) L).length; omega
  have hb : ∀ t ∈ s, (encT t).length ≤ 5 * (encL L).length + 7 := by
    intro t ht
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := hall t ht
    have e1 : Nat.size t.1 ≤ (encL L).length :=
      le_trans (size_le_self' _) (by omega)
    have e2 : Nat.size t.2.1 ≤ (encL L).length := le_trans (size_mono h2.le) hL2
    have e3 : Nat.size t.2.2 ≤ (encL L).length + 5 := by
      have j1 := job_size L t.1
      have j2 : Nat.size (job L t.1).2.2 ≤ (encT (job L t.1)).length := by
        have a := enc_le_pair_right encNat (encPair encNat encNat) (job L t.1)
        have b := enc_le_pair_right encNat encNat (job L t.1).2
        rw [len_encNat] at b
        change _ ≤ (encPair encNat (encPair encNat encNat) (job L t.1)).length
        omega
      have := size_mono (show t.2.2 ≤ (job L t.1).2.2 by omega)
      omega
    show (encPair encNat (encPair encNat encNat) t).length ≤ _
    rw [length_encPair, length_encPair, len_encNat, len_encNat, len_encNat]
    omega
  have hlen : s.length ≤ (encL L).length := by
    have hsub : s.map (·.1) ⊆ List.range L.2.length := by
      intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      exact List.mem_range.2 (hall t ht).1.1.1
    have := (List.Nodup.subperm hnd hsub).length_le
    simp only [List.length_map, List.length_range] at this
    omega
  have := length_encList_le encT s hb
  unfold sbound
  change (encList encT s).length ≤ _
  calc (encList encT s).length ≤ s.length * (2 * (5 * (encL L).length + 7) + 1) := this
    _ ≤ _ := Nat.mul_le_mul_right _ hlen
abbrev encEx : (ℕ × ℕ × LInst) ↪ List Bool := encPair encNat (encPair encUnary encL)
theorem exAlg_poly : ComputableInPolyTime exAlg encEx encS := by
  unfold exAlg
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encUnary)
    (encL := encList encUnary)
    (list := fun x : ℕ × ℕ × LInst => List.range x.2.1) (init := fun _ => [])
    (step := fun x best t => better x.2.2 best (cand x.2.2 x.2.1 t))
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun x => sbound x.2.2) ⟨PolyBounded.of_forall_le 15 2 (fun x => ?_), ?_⟩
  · have h1 : (encL x.2.2).length ≤ (encEx x).length := by
      have a := enc_le_pair_right encNat (encPair encUnary encL) x
      have b := enc_le_pair_right encUnary encL x.2
      change _ ≤ (encPair encNat (encPair encUnary encL) x).length; omega
    unfold sbound
    nlinarith
  · intro x best t _
    have := feasB_size x.2.2 _ (feasB_better' x.2.2 best (cand x.2.2 x.2.1 t))
    omega
end CoordBoundaries.Throughput.Alg.Exact
namespace CoordBoundaries.Throughput.Alg
theorem exists_exact' : ∃ (ex : ℕ × ℕ × LInst → LSched) (e : ℕ → ℕ),
    Turing.MultiTapeTM.ComputableInPolyTime ex
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encL)) encS ∧
    (∀ x, feasB x.2.2 (ex x) = true) ∧
    ∀ I : Instance, I.Valid → ∀ H fuel : ℕ, OPT I < H → (I.n + 2) ^ e H ≤ fuel →
      OPT I ≤ (ex (H, fuel, ofInst I)).length :=
  ⟨Exact.exAlg, fun H => 2 * H, Exact.exAlg_poly, Exact.exAlg_feasB,
    fun I hI H fuel hH hf => Exact.exAlg_correct I hI H fuel hH hf⟩
end CoordBoundaries.Throughput.Alg
end


