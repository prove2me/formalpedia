-- Prove2me | Definitions.hex_e4.hex_c7.Def_CCT_SPC_U17
-- name    : CCT_SPC_U17
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:29:40.620486+00:00
-- url     : https://prove2.me/theorems/e4c7c33b-8492-5f71-b097-37588af71752
-- title:
--   Schedule-and-packing word program, support unit 17
-- statement:
--   Support unit 17 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPX`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_7f.hex_ab.Def_CCT_SPC_U16

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ChenCapacityTerminals.Exact.SPI.SPX

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI

theorem spx_keep_wv : ∀ z : Fin NV, 57 ≤ z.val → z.val ≤ 60 → z ∉ wv (sfor 2 3 50 0 dbody) := by
  decide

theorem spx_keep_wa : ∀ t : Fin NA, t ∈ [17, 18, 19, 20, 21, 24, 31, 2, 10] → t ∉ wa dbody := by
  decide

theorem spx_mem_getD (cs : List (INode × ℕ)) (i : ℕ) (hi : i < cs.length) : cs.getD i d0 ∈ cs := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem spx_kb_of (W FP T B : ℕ) (hTB : T + 2 ≤ B)
    (h : 2 ^ 20 * (FP + 1) * B ^ 6 < 2 ^ (W - 1)) : KB W (64 * (FP + 1) * (T + 2)) := by
  have h1 : B ≤ B ^ 6 := Nat.le_self_pow (by norm_num) B
  have h2 : (FP + 1) * (T + 2) ≤ (FP + 1) * B ^ 6 := Nat.mul_le_mul_left _ (by omega)
  have h3 : 200 * (64 * (FP + 1) * (T + 2) + 1) ≤ 2 ^ (W - 1) := by
    have : 1 ≤ (FP + 1) * (T + 2) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  unfold KB; exact_mod_cast h3

end ChenCapacityTerminals.Exact.SPI.SPX

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
open ChenCapacityTerminals.Exact.SPI.SPX

abbrev blockProg : HS := SPX.blockProg

set_option maxHeartbeats 1000000 in
theorem spx_final : BlockSpec SPX.blockProg := by
  refine ⟨5000, ?_⟩
  intro W O G r L cs nxt c0 A hG hr hO hGp hFr hL hL1 hinc hcs0 hwf hCA hcapG hLt hc0 hnx h50 h51
    hNd hval hVB
  have hqs : (cs.map fun p => (compOf p.1 p.2).query (2 * L)) = qsOf (2 * L) cs := rfl
  rw [hqs] at hval hVB ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = fpOf A := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = nsum (qsOf (2 * L) cs) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (joinArcs (qsOf (2 * L) cs) 2).length := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = tcap G := ⟨_, rfl⟩
  have hN : joinN (qsOf (2 * L) cs) = 2 + S0 := by rw [hS0]; rfl
  have hV : flowVolume [joinQ (qsOf (2 * L) cs)] = 2 + S0 + M := by
    simp [flowVolume, joinQ, hN, hM]
  rw [hV] at hVB ⊢
  rw [← hq] at hVB ⊢
  obtain ⟨FP, hFP⟩ : ∃ FP, FP = q + 5000 * (2 + S0 + M + cs.length + 1) := ⟨_, rfl⟩
  rw [← hFP] at hVB
  obtain ⟨K, hKd⟩ : ∃ K, K = 64 * (FP + 1) * (T + 2) := ⟨_, rfl⟩
  have hK : KB W K := by
    rw [hKd]; exact spx_kb_of W FP T _ (by rw [hT]; omega) hVB
  have hW : 1 ≤ W := by
    by_contra hw
    unfold ValB at hVB
    have : W - 1 = 0 := by omega
    rw [this] at hVB
    simp at hVB
  have hK1 : 128 * (FP + 1) ≤ K := by
    rw [hKd]; have := Nat.mul_le_mul_left (64 * (FP + 1)) (show 2 ≤ T + 2 by omega); linarith
  have hK2 : 64 * (T + 2) ≤ K := by
    rw [hKd]; have := Nat.mul_le_mul_right (T + 2) (show 64 ≤ 64 * (FP + 1) by omega); linarith
  have hq56 : A.v 56 = q := by
    have := hFr.1; simp only [hq, fpOf, gFP] at this ⊢; omega
  have hcw : ∀ i < cs.length, CW (cs.getD i d0).1 (cs.getD i d0).2 :=
    fun i hi => spx_cw_of G _ (hwf _ (spx_mem_getD cs i hi))
  have hcsA : ∀ i < cs.length, 0 ≤ A.a 26 i ∧ (A.a 26 i).toNat + nodeSz (cs.getD i d0).1 ≤ q ∧
      NodeAtI A (A.a 26 i).toNat (cs.getD i d0).1 ∧ A.a 27 i = (cs.getD i d0).2 := by
    intro i hi; rw [hq]; exact hCA i hi

  have hszS : ∑ j ∈ Finset.range cs.length, szOf cs j ≤ 15 * cs.length + 3 * M + 2 * S0 := by
    have := spx_sum_comp (2 * L) cs (fun p => nodeSz p.1 + 10) 15 3 2 (fun p hp => by
      have hc := spx_cw_of G p (hwf p hp)
      rw [spx_cq_m, spx_cq_n]; have := hc.Jk
      unfold nodeSz nIOf; split_ifs <;> omega)
    rw [← hM, ← hS0] at this; exact this
  have hdS : ∑ k ∈ Finset.range cs.length, (dCost (cs.getD k d0).1 + 7) ≤
      1007 * cs.length + 1000 * M + 2000 * S0 := by
    have := spx_sum_comp (2 * L) cs (fun p => dCost p.1 + 7) 1007 1000 2000 (fun p hp => by
      have hc := spx_cw_of G p (hwf p hp)
      rw [spx_cq_m, spx_cq_n]; have := hc.Jk
      unfold dCost nIOf; split_ifs <;> omega)
    rw [← hM, ← hS0] at this; exact this
  have hfc : frontCost (2 * L) cs ≤ 1500 * (S0 + M + cs.length + 1) := by
    unfold frontCost SPX.flowCost; rw [spx_wTot]
    simp only [joinQ]; rw [hN, ← hS0, ← hM]; omega

  obtain ⟨t, B', E, ht, hP⟩ := spx_front (O := O) K hK A L q cs hq56 hL h50 hcsA hcw hval
    (fun Q hQ a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hQ
      rw [spx_cq] at ha
      simp only [List.mem_append, List.mem_map] at ha
      rcases ha with ha | ⟨t, _, rfl⟩
      · have := hcapG p hp a ha; rw [← hT] at this; omega
      · dsimp only; omega)
    (by rw [hN, ← hM]; omega)
    (∑ k ∈ Finset.range cs.length, (dCost (cs.getD k d0).1 + 7) + 20)
    (fun B => ∃ Bf, FrontPost A (2 * L) q cs (O (joinQ (qsOf (2 * L) cs))).shore Bf ∧
      ChenCapacityTerminals.Exact.SPI.SPX.DInv Bf (2 * L) (q + 4 + 4 * M + (2 + S0)) cs (O (joinQ (qsOf (2 * L) cs))).shore c0 nxt
        cs.length B ∧
      (∀ z, z ∉ wv (sfor 2 3 50 0 dbody) → B.v z = Bf.v z) ∧ (∀ t, t ∉ wa dbody → B.a t = Bf.a t))
    (fun Bf hF => by
      have hF' := hF
      obtain ⟨f0, f1, f6, f7, f33, f56, fv, fa, f28, fe1, fbits, fe2⟩ := hF'
      rw [← hM] at f33 f56 fbits fe2
      rw [hN] at f56 fbits fe2
      have hfpBf : fpOf Bf = q + 4 + 4 * M + (2 + S0) := by simp only [fpOf, gFP, f56]; omega
      have D := spx_decode (O := O) K hK Bf (2 * L) (q + 4 + 4 * M) (q + 4 + 4 * M + (2 + S0)) cs
        (O (joinQ (qsOf (2 * L) cs))).shore c0 nxt f0 f1
        (by rw [fv 50 (by decide) (by decide)]; exact h50) f33 f56
        (by rw [fv 51 (by decide) (by decide)]; exact h51)
        (fun i hi => by
          obtain ⟨c1, c2, c3, c4⟩ := hcsA i hi
          rw [fa 26 (by decide) (by decide), fa 27 (by decide) (by decide)]
          exact ⟨c1, by omega, spx_nodeAt_mono c3 (fun a ha => fe1 a (by omega)), c4⟩)
        hcw f28 (fun x hx => by rw [hN] at hx; exact fbits x hx) (by rw [hN])
        (spx_incAt_mono hinc ⟨fv 61 (by decide) (by decide), fv 62 (by decide) (by decide),
          fv 63 (by decide) (by decide)⟩ (by rw [hfpBf, ← hq]; omega) (fun a ha => fe1 a (by omega)))
        (spx_nodesAt_mono hNd (by rw [hfpBf, ← hq]; omega) (fun a ha => fe1 a (by omega))
          (fun i _ => by simp only [aL1]; rw [fa 25 (by decide) (by decide)]))
        (by omega) (by omega) (by rw [← hT] at hc0; omega)
        (fun j hj e he => by
          have hcp := hcapG _ (spx_mem_getD cs j hj) e he
          rw [← hT] at hcp
          obtain ⟨-, c2, -, -⟩ := hcsA j hj
          have hm : (cs.getD j d0).1.arcs.length ≤ FP := by unfold nodeSz at c2; omega
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc e.capacity * ((cs.getD j d0).1.arcs.length + 1) ≤ (T + 2) * (FP + 1) :=
                Nat.mul_le_mul (by omega) (by omega)
            _ ≤ K := by rw [hKd, Nat.mul_assoc, Nat.mul_comm (T + 2)]; omega)
      exact D.mono le_rfl (fun B hB => ⟨Bf, hF, hB⟩))
  refine ⟨t, _, B', EX.sim hW E, by omega, ?_⟩
  obtain ⟨Bf, hF, ⟨d1, d2, d3, d4, d5, d6, d7⟩, dv, da⟩ := hP
  obtain ⟨f0, f1, f6, f7, f33, f56, fv, fa, f28, fe1, fbits, fe2⟩ := hF
  rw [← hM, hN] at fe2
  have hvk : ∀ z : Fin NV, 57 ≤ z.val → z.val ≤ 60 → B'.v z = A.v z := by
    intro z h1 h2
    have n56 : z ≠ 56 := by intro h; subst h; exact absurd h1 (by decide)
    rw [dv z (spx_keep_wv z h1 h2), fv z (by omega) n56]
  have hak : ∀ t : Fin NA, t ∈ [17, 18, 19, 20, 21, 24, 31, 2, 10] → B'.a t = A.a t := by
    intro t ht
    have n28 : t ≠ 28 := by intro h; subst h; exact absurd ht (by decide)
    have n29 : t ≠ 29 := by intro h; subst h; exact absurd ht (by decide)
    rw [da t (spx_keep_wa t ht), fa t n28 n29]
  rw [spx_blockOut]
  refine ⟨rfl, ⟨by rw [← hq]; omega, fun t ht => hak t (by
      rcases ht with rfl | rfl | rfl | rfl <;> decide),
    fun s _ => by rw [hak aG (by decide)], hvk gN (by decide) (by decide),
    hvk gR (by decide) (by decide), hvk gL (by decide) (by decide), hvk gD (by decide) (by decide),
    hak 2 (by decide), hak 10 (by decide)⟩, ⟨d2, fun j hj => ?_⟩, by rw [← hq] at *; omega,
    fun j hj => ?_, hak aA (by decide), hak aL0 (by decide),
    hvk gL (by decide) (by decide), d1, d6, d7⟩
  · rw [d5 j (Or.inr hj), fe2 j (by omega)]; exact hFr.2 j (by rw [← hq]; omega)
  · rw [d5 j (Or.inl (by omega)), fe1 j hj]

end ChenCapacityTerminals.Exact.SPI

theorem ChenCapacityTerminals.Exact.SPI.SPX.spx_final :
    ChenCapacityTerminals.Exact.SPI.BlockSpec ChenCapacityTerminals.Exact.SPI.SPX.blockProg :=
  ChenCapacityTerminals.Exact.SPI.spx_final


end


