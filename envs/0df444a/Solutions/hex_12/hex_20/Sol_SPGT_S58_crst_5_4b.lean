-- Prove2me | solution 1 for SPGT.S58.crst_5_4b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:49:38.673442+00:00
-- url     : https://prove2.me/submissions/1ee6a754-754b-41f5-964e-fec6aab1228a

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_8a.hex_5f.Thm_SPGT_S58_crst_7_5
import Theorems.hex_3a.hex_80.Thm_SPGT_S58_crst_8_5
import Theorems.hex_a1.hex_66.Thm_SPGT_S58_appearance_strip
import Theorems.hex_24.hex_67.Thm_SPGT_S58_exists_maximal_strip
import Theorems.hex_67.hex_22.Thm_SPGT_S58_crst_8_6_claim1
import Theorems.hex_03.hex_1a.Thm_SPGT_S58_crst_8_6_noY
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
theorem S58c_other_nbr {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    (hJ : IsThreeConn J) (u v : W) (huv : J.Adj u v) : ∃ w, J.Adj u w ∧ w ≠ v := by
  classical
  have hc := hJ.2 {v} (by simp)
  have hcard : 0 < (Finset.univ.erase u |>.erase v).card := by
    have h1 := hJ.1
    rw [Finset.card_erase_of_mem (by simp [huv.ne.symm]), Finset.card_erase_of_mem (by simp)]
    rw [Finset.card_univ]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u |>.erase v).card)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
  have hu' : u ∈ ((↑({v} : Finset W) : Set W)ᶜ) := by simp [huv.ne]
  have ht' : t ∈ ((↑({v} : Finset W) : Set W)ᶜ) := by simp [ht.1]
  obtain ⟨p⟩ := hc.preconnected ⟨u, hu'⟩ ⟨t, ht'⟩
  cases p with
  | nil => exact absurd rfl ht.2
  | @cons _ w _ h _ =>
    refine ⟨w.1, h, ?_⟩
    have := w.2
    simpa using this
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G) (R : W → W → List V)
    (hR : IsAppearance J G R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧ ¬ AppearsK4Nondegenerate Gᶜ) :
    (∀ x, x ∈ appVerts J R) ∨ (¬ IsK33App J R ∧ IsProperTwoJoin G) ∨
      AdmitsBalancedSkewPartition G := by
  by_cases hO : ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R'
  · obtain ⟨R', hR', hO'⟩ := hO
    rcases SPGT.S58.crst_7_5 G hG J hJ R' hR' hO' with h | h
    · exact absurd h hnoE
    · exact Or.inr (Or.inr h)
  obtain ⟨hS0, hR0⟩ := SPGT.S58.appearance_strip J G R hR
  obtain ⟨S, N, hmax, hsub, hcap, hN⟩ :=
    SPGT.S58.exists_maximal_strip J G (fun u v => appS R u v) (appN J R) hS0
  have hS := hmax.1
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hS
  obtain ⟨a1, a2, a3, a4, a5⟩ := hR
  have memS : ∀ u v, J.Adj u v → ∀ z ∈ R u v, z ∈ S u v := by
    intro u v huv z hz
    have : z ∈ S u v ∩ ssVerts J (fun u v => appS R u v) := by
      rw [hcap u v huv]; exact hz
    exact this.1
  have memN : ∀ u v, J.Adj u v → ∀ z ∈ R u v, (z ∈ N u ↔ (R u v).head? = some z) := by
    intro u v huv z hz
    constructor
    · intro hzN
      obtain ⟨w, huw, hwv⟩ := S58c_other_nbr J hJ u v huv
      obtain ⟨x, hx⟩ : ∃ x, (R u w).head? = some x := by
        rcases h : (R u w).head? with _ | x
        · exact absurd (List.head?_eq_none_iff.mp h) (a1 u w huw).1.1
        · exact ⟨x, rfl⟩
      have hxR : x ∈ R u w := List.mem_of_head? hx
      have hxN : x ∈ N u := hN u ⟨w, huw, hx⟩
      have hadj : G.Adj z x :=
        (s6 u v w huv huw (Ne.symm hwv) z (memS u v huv z hz) x (memS u w huw x hxR)).mpr
          ⟨hzN, hxN⟩
      exact ((a4 u v w huv huw (Ne.symm hwv) z hz x hxR).mp hadj).1
    · intro hh; exact hN u ⟨v, huv, hh⟩
  have hRc : IsChoiceOfRungs J G S N R := by
    intro u v huv
    refine ⟨⟨(a1 u v huv).1, memS u v huv, memN u v huv, ?_⟩, (a1 u v huv).2⟩
    intro z hz
    have hz' : z ∈ R v u := by rw [(a1 u v huv).2]; exact List.mem_reverse.mpr hz
    rw [memN v u huv.symm z hz', (a1 u v huv).2, List.head?_reverse]
  have hK4 : IsK4Graph J → IsNondegenerateSS J G S N ∧
      ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R' := by
    intro hK
    refine ⟨⟨R, hRc, fun hd => ?_⟩, hO⟩
    obtain ⟨⟨φ⟩, -⟩ := (hdeg hd).1
    obtain ⟨ψ⟩ := hK
    have e1 := Fintype.card_congr φ.toEquiv
    have e2 := Fintype.card_congr ψ.toEquiv
    simp at e1 e2
    omega
  by_cases hY : ∃ y, IsMajor J G S N y
  · obtain ⟨y, hy⟩ := hY
    exact Or.inr (Or.inr (SPGT.S58.crst_8_6_claim1 G hG J hJ hnoE S N hmax R hRc hdeg hO y hy))
  · push Not at hY
    exact SPGT.S58.crst_8_6_noY G hG J hJ hnoE S N hmax R hRc hdeg hO hY
      (fun F hF hFd => SPGT.S58.crst_8_5 G hG J hJ S N hmax hnoE hK4 F hF hFd
        (fun f _ => hY f))
