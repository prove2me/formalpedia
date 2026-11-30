-- Prove2me | Definitions.hex_11.hex_b6.Def_CB_95
-- name    : CB_95
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:18.848207+00:00
-- url     : https://prove2.me/theorems/11b6c942-42ac-5456-b3f6-f519cd6f6583
-- title:
--   Coordinating Boundaries library, part 95
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DAG.PolyA` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_94`, `Definitions.Def_CB_29`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_69.hex_9a.Def_CB_94
import Definitions.hex_39.hex_e7.Def_CB_29

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1 M1.R1.Ex
abbrev encIn : DIn ↪ List Bool :=
  encPair (encPair encNat encUnary) (encPair encPL (encPair encRho (encPair encNat
    (encPair (encList encNat) (encPair (encList encNat) encL)))))
theorem maxL_poly : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun l : List ℕ => l) (init := fun _ => 0) (step := fun _ c t => max c t)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun l => (encList encNat l).length) ⟨PolyBounded.of_forall_le 1 1 (fun l => by nlinarith), ?_⟩
  intro l c t ht
  simp only [len_encNat]
  have h1 := size_max c t
  have h2 := elem_le encNat l t ht
  rw [len_encNat] at h2
  omega
theorem foldl_max_eq : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = max a (l.foldr max 0) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih => intro a; simp only [List.foldl_cons, List.foldr_cons, ih]; omega
theorem kap_eq (rs : List (List ℕ)) :
    kap rs = (rs.map fun ρ => ρ.foldl max 0).foldl max 0 + 1 := by
  unfold kap
  rw [foldl_max_eq]
  simp only [Nat.zero_max]
  congr 2
  congr 1
  funext ρ; rw [foldl_max_eq]; simp
section
variable {γ : Type} {enc : γ ↪ List Bool}
local notation "T" => ComputableTidilyInPolyTime
variable {x : γ → DIn} (hx : T x enc encIn)
include hx
theorem Kx_t : T (fun g => Kx (x g)) enc encNat := hx.fst'.fst'
theorem fu_t : T (fun g => fu (x g)) enc encUnary := hx.fst'.snd'
theorem fuB_t : T (fun g => fu (x g)) enc encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp (fu_t hx)
theorem plx_t : T (fun g => plx (x g)) enc encPL := hx.snd'.fst'
theorem rsx_t : T (fun g => rsx (x g)) enc encRho := hx.snd'.snd'.fst'
theorem kx_t : T (fun g => kx (x g)) enc encNat := hx.snd'.snd'.snd'.fst'
theorem hlx_t : T (fun g => hlx (x g)) enc (encList encNat) := hx.snd'.snd'.snd'.snd'.fst'
theorem alx_t : T (fun g => alx (x g)) enc (encList encNat) := hx.snd'.snd'.snd'.snd'.snd'.fst'
theorem Lx_t : T (fun g => Lx (x g)) enc encL := hx.snd'.snd'.snd'.snd'.snd'.snd'
theorem kap_t : T (fun g => kap (rsx (x g))) enc encNat := by
  simp only [kap_eq]
  refine ComputableTidilyInPolyTime.binary_add' ?_ (ComputableTidilyInPolyTime.const 1)
  have hm : T (fun g => (rsx (x g)).map fun ρ => ρ.foldl max 0) enc (encList encNat) :=
    ComputableTidilyInPolyTime.mapWithInput (rsx_t hx)
      (maxL_poly.tidy.comp (ComputableTidilyInPolyTime.snd _ _))
  exact maxL_poly.tidy.comp hm
theorem cK_t : T (fun g => cK (x g)) enc encNat := minT (kap_t hx) (fuB_t hx)
theorem cKU_t : T (fun g => cK (x g)) enc encUnary :=
  ComputableTidilyInPolyTime.binary_to_unary_bounded (cK_t hx) (fu_t hx) (fun g => min_le_right _ _)
theorem P2_t : T (fun g => P2 (x g)) enc encNat :=
  ComputableTidilyInPolyTime.binary_two_pow.comp (cKU_t hx)
theorem Hh_t : T (fun g => Hh (x g)) enc encNat := hiB_t (plx_t hx) (kx_t hx)
theorem Lo_t : T (fun g => Lo (x g)) enc encNat := loB_t (plx_t hx) (kx_t hx)
theorem Md_t : T (fun g => Md (x g)) enc encNat :=
  maxT (ComputableTidilyInPolyTime.const 1) (minT (Lx_t hx).fst' (Kx_t hx))
theorem nS_t : T (fun g => nS (x g)) enc encNat := by
  unfold nS
  refine ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.binary_mul'
    (ComputableTidilyInPolyTime.binary_mul' (lenB (rsx_t hx)) (Md_t hx)) (P2_t hx))
    (ComputableTidilyInPolyTime.binary_add' (Hh_t hx) (ComputableTidilyInPolyTime.const 1))
end
end CoordBoundaries.Throughput.M2.DAG
end


