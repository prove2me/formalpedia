-- Prove2me | solution 1 for Noncomputability.Advances.blocklength_from_constructions
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:18:59.412428+00:00
-- url     : https://prove2.me/submissions/cfef3cd9-2e5b-45e4-ad0e-d66d8e76743f

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_3f.hex_ca.Def_NCCode06
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Advances.Oracle.Block -/
section
/-! # No computable cutoff, even on the promised inputs -/
namespace Noncomputability.Advances

theorem blocklength_from_constructions
    (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ : ℚ) (hd : 0 < δ) (K : ℝ) (hk : 0 < K)
    (L : MatrixCode →. ℕ) (hr : Partrec L)
    (ht : ∀ s T, Encodes s T → CloseRates δ T → ∃ l ∈ L s, 0 < l) :
    ∃ s T l, Encodes s T ∧ CloseRates δ T ∧ l ∈ L s ∧ 0 < l ∧
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j := by
  have hd' : 0 < (δ : ℝ) := by exact_mod_cast hd
  obtain ⟨M,u,⟨s,hs,enc⟩,hu,pr,yes,no⟩ :=
    capacity_margin tests entropy share δ hd Channel.Q quantum_interval
      (K + δ + 3 / Real.log 2)
  choose l hl lp using fun i => ht _ _ (enc i) (pr i)
  have hc : Computable l := (hr.comp hs).of_eq_tot hl
  obtain ⟨p,hp,below,detect⟩ := window (M := M) ⟨s,hs,enc⟩ hu hc
  have hit : ∃ c : Nat.Partrec.Code, (c.eval 0).Dom ∧ ∃ k, p (c,k) := by
    by_contra! bad
    refine not_re_of_halting_separation p bad ?_ hp
    intro c hc
    obtain ⟨k,hk⟩ := no c hc
    exact ⟨k,detect _ (by linarith)⟩
  obtain ⟨c,halt,k,hk'⟩ := hit
  let i : Stage := (c,k)
  refine ⟨s i,M i,l i,enc i,pr i,hl i,lp i,fun j hj => ?_⟩
  have gap : K < (M i).Q - (M i).c j := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhigh : u i + (K + δ + 3 / Real.log 2) < (M i).Q := yes c halt k
    have hlow : (M i).q j < u i := below i hk' j hj
    linarith only [hhigh,hlow,pr i j,show 0 < 3 / Real.log 2 by positivity]
  have hpc := (M i).p_le_c j
  have hqp := (M i).q_le_p j
  have hQP := (M i).Q_le_P
  have hPC := (M i).P_le_C
  exact ⟨gap, by linarith, by linarith, by linarith⟩

end Noncomputability.Advances
end

open Noncomputability

theorem solution : ∀ (tests : HardTests) (entropy : EntropyConstruction) (share : SharingConstruction)
    (δ : ℚ) (hd : 0 < δ) (K : ℝ) (hk : 0 < K)
    (L : MatrixCode →. ℕ) (hr : Partrec L)
    (ht : ∀ s T, Encodes s T → CloseRates δ T → ∃ l ∈ L s, 0 < l),
    ∃ s T l, Encodes s T ∧ CloseRates δ T ∧ l ∈ L s ∧ 0 < l ∧
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j :=
  @Noncomputability.Advances.blocklength_from_constructions
