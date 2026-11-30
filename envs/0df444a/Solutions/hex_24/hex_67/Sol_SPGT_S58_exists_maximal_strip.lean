-- Prove2me | solution 1 for SPGT.S58.exists_maximal_strip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:38.902061+00:00
-- url     : https://prove2.me/submissions/50e01e91-2c06-4ede-ac8e-0615d02495ea

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) :
    ∃ (S' : W → W → Set V) (N' : W → Set V), IsMaximalSS J G S' N' ∧
      ssVerts J S ⊆ ssVerts J S' ∧ (∀ u v, J.Adj u v → S' u v ∩ ssVerts J S = S u v) ∧
      ∀ v, N v ⊆ N' v := by
  have key : ∀ k : ℕ, ∀ (S : W → W → Set V) (N : W → Set V), IsStripSystem J G S N →
      Fintype.card V - (ssVerts J S).ncard ≤ k →
      ∃ (S' : W → W → Set V) (N' : W → Set V), IsMaximalSS J G S' N' ∧
        ssVerts J S ⊆ ssVerts J S' ∧ (∀ u v, J.Adj u v → S' u v ∩ ssVerts J S = S u v) ∧
        ∀ v, N v ⊆ N' v := by
    intro k
    induction k with
    | zero =>
      intro S N hS hk
      refine ⟨S, N, ⟨hS, ?_⟩, subset_rfl, ?_, fun v => subset_rfl⟩
      · rintro ⟨S1, N1, -, hlt, -, -⟩
        have h1 : (ssVerts J S).ncard < (ssVerts J S1).ncard := Set.ncard_lt_ncard hlt
        have h2 : (ssVerts J S1).ncard ≤ Fintype.card V := by
          rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
        omega
      · intro u v huv
        apply Set.inter_eq_left.mpr
        intro y hy; exact ⟨u, v, huv, hy⟩
    | succ k ih =>
      intro S N hS hk
      by_cases hmax : IsMaximalSS J G S N
      · refine ⟨S, N, hmax, subset_rfl, ?_, fun v => subset_rfl⟩
        intro u v huv
        apply Set.inter_eq_left.mpr
        intro y hy; exact ⟨u, v, huv, hy⟩
      · have : ∃ (S1 : W → W → Set V) (N1 : W → Set V),
            StrongPerfectGraph.LineGraph.IsStripSystem J G S1 N1 ∧
            ssVerts J S ⊂ ssVerts J S1 ∧ (∀ u v, J.Adj u v → S1 u v ∩ ssVerts J S = S u v) ∧
            ∀ v, N v ⊆ N1 v := by
          by_contra hc; exact hmax ⟨hS, hc⟩
        obtain ⟨S1, N1, hS1, hlt, hcap, hN⟩ := this
        have h1 : (ssVerts J S).ncard < (ssVerts J S1).ncard := Set.ncard_lt_ncard hlt
        obtain ⟨S2, N2, hm2, hsub2, hcap2, hN2⟩ := ih S1 N1 hS1 (by omega)
        refine ⟨S2, N2, hm2, hlt.subset.trans hsub2, ?_, fun v => (hN v).trans (hN2 v)⟩
        intro u v huv
        have e : ssVerts J S1 ∩ ssVerts J S = ssVerts J S := Set.inter_eq_right.mpr hlt.subset
        calc S2 u v ∩ ssVerts J S = S2 u v ∩ (ssVerts J S1 ∩ ssVerts J S) := by rw [e]
          _ = (S2 u v ∩ ssVerts J S1) ∩ ssVerts J S := (Set.inter_assoc _ _ _).symm
          _ = S u v := by rw [hcap2 u v huv, hcap u v huv]
  exact key _ S N hS le_rfl
