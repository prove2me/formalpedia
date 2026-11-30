-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.dagCheck_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:53:53.977617+00:00
-- url     : https://prove2.me/submissions/7436a89e-bf4a-4855-9e75-1cc4dc028f0e

import Theorems.hex_35.hex_3d.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_codec_network
import Theorems.hex_47.hex_20.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_nshape_iff
import Theorems.hex_3a.hex_d0.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_aparse_aprint
import Theorems.hex_fe.hex_c9.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_netOK_iff
import Theorems.hex_56.hex_f9.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_ansOK_iff

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem solution (k : ℕ) (x y : List Bool) :
    dagCheck k x y = true ↔ (bounded dagSearch k).valid x ∧ (bounded dagSearch k).answer x y := by
  have hEnc : ∀ (G : Network) (a : SparseAnswer G), encSparseAnswer G a = aprint (List.ofFn a) := by
    intro G a; rfl
  have hnP : ∀ G : Network, nP (dataOf G) = G.players := by
    intro G; simp [nP, dataOf]
  constructor
  · intro h
    simp only [dagCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hpr, hsh⟩, hnet⟩, hapr⟩, hlen⟩, hans⟩, hk⟩ := h
    obtain ⟨G, hGd, hV, hP⟩ := (nshape_iff _).1 hsh
    rw [← hGd] at hpr hnet hlen hans
    have hx : encNetwork G = x := by rw [← (codec_network G).2]; exact hpr
    obtain ⟨hval, hdag, hsimp⟩ := (netOK_iff G hV hP).1 hnet
    rw [hnP] at hlen
    let a : SparseAnswer G := fun i => (aparse y).get ⟨i.val, by rw [hlen]; exact i.isLt⟩
    have ha : List.ofFn a = aparse y := by
      apply List.ext_get
      · simp [hlen]
      · intro n h1 h2; simp [a]
    rw [← ha] at hans hapr
    refine ⟨⟨G, hval, hdag, hsimp, hx⟩, ⟨G, hval, hx, a, ?_, (ansOK_iff G hval hdag a).1 hans⟩, hk⟩
    rw [hEnc]; exact hapr
  · rintro ⟨⟨G1, hv1, hd1, hs1, hx1⟩, ⟨G, hval, hx, a, hy, hsv⟩, hk⟩
    have hpx : nparse x = dataOf G := by rw [← hx]; exact (codec_network G).1
    have hpx1 : nparse x = dataOf G1 := by rw [← hx1]; exact (codec_network G1).1
    have hnet1 : netOK (dataOf G1) = true :=
      (netOK_iff G1 hv1.2.1 hv1.1).2 ⟨hv1, hd1, hs1⟩
    have hnet : netOK (dataOf G) = true := by rw [← hpx, hpx1]; exact hnet1
    have hdag : NetworkDAG G := ((netOK_iff G hval.2.1 hval.1).1 hnet).2.1
    have hya : aparse y = List.ofFn a := by rw [← hy, hEnc, aparse_aprint]
    simp only [dagCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hk⟩
    · rw [hpx, (codec_network G).2, hx]
    · rw [hpx]; exact (nshape_iff _).2 ⟨G, rfl, hval.2.1, hval.1⟩
    · rw [hpx]; exact hnet
    · rw [hya, ← hEnc, hy]
    · rw [hya, hpx, hnP]; simp
    · rw [hya, hpx]; exact (ansOK_iff G hval hdag a).2 hsv
