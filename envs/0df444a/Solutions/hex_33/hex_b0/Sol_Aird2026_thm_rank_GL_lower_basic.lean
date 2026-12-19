-- Prove2me | solution 1 for Aird2026.thm_rank_GL_lower_basic
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:33:19.906185+00:00
-- url     : https://prove2.me/submissions/1a7353a5-1b9e-4036-9490-a3d45a2f6186

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups
namespace C6

lemma mem_set {G : Type*} [Group G] [Finite G] :
    ∃ k, k ∈ {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤} := by
  classical
  haveI := Fintype.ofFinite G
  exact ⟨_, Finset.univ, rfl, by simp⟩

lemma grank_mono {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (hf : Function.Surjective f) : Aird2026.grank H ≤ Aird2026.grank G := by
  classical
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem (mem_set (G := G))
  unfold Aird2026.grank
  refine le_trans (Nat.sInf_le ⟨S.image f, rfl, ?_⟩) ?_
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hc, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hf
  · rw [← hS]; exact Finset.card_image_le

lemma two_le {G : Type*} [Group G] [Finite G] (a b : G) (hab : a * b ≠ b * a) :
    2 ≤ Aird2026.grank G := by
  classical
  by_contra hlt
  push_neg at hlt
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem (mem_set (G := G))
  have hk : S.card ≤ 1 := by
    have : Aird2026.grank G = S.card := hS.symm
    omega
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hk
  have hle : Subgroup.closure (S : Set G) ≤ Subgroup.zpowers x := by
    rw [Subgroup.closure_le]
    intro y hy
    have := hx hy
    simp at this
    subst this
    exact Subgroup.mem_zpowers y
  rw [hc] at hle
  have ha := hle (Subgroup.mem_top a)
  have hb := hle (Subgroup.mem_top b)
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  exact hab ((Commute.refl x).zpow_zpow i j |>.eq)

lemma det_surj (n m : ℕ) [NeZero m] (hn : 2 ≤ n) :
    Function.Surjective (Matrix.GeneralLinearGroup.det : Aird2026.GLnm n m →* (ZMod m)ˣ) := by
  intro u
  have : NeZero n := ⟨by omega⟩
  refine ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal fun i : Fin n => if i = 0 then (u : ZMod m) else 1) ?_, ?_⟩
  · simp [Matrix.det_diagonal]
  · ext
    simp [Matrix.det_diagonal]


theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ Aird2026.grank (Aird2026.GLnm n m) ∧ Aird2026.unitRank m ≤ Aird2026.grank (Aird2026.GLnm n m) := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fact (1 < m) := ⟨by omega⟩
  constructor
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hji : j ≠ i := hij.symm
    refine two_le (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (1 : ZMod m)))
      (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hji (1 : ZMod m))) ?_
    intro h
    have h2 := congrArg (fun g : Aird2026.GLnm n m => ((g : Matrix (Fin n) (Fin n) (ZMod m))) i i) h
    simp [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply, hij, hji, Finset.sum_add_distrib, add_mul, mul_add ] at h2
  · exact grank_mono _ (det_surj n m hn)

end C6

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ Aird2026.grank (Aird2026.GLnm n m) ∧ Aird2026.unitRank m ≤ Aird2026.grank (Aird2026.GLnm n m) :=
  C6.main n m hn hm
