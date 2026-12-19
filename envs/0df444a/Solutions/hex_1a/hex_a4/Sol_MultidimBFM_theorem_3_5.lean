-- Prove2me | solution 1 for MultidimBFM.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:11.992088+00:00
-- url     : https://prove2.me/submissions/0ffaf994-90c2-493d-9d7b-530454e0698d

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism
open MultidimBFM

theorem solution :
    ∃ (n k : ℕ) (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ),
      IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ M : DetMech n k, M.IsTruthful owner (additiveCostClass owner) →
          (∀ c, InClass (additiveCostClass owner) c → totalCost owner c (M.alloc c) ≤ B) →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optAlg owner v B c ∧
            v (M.alloc c) ≤ optAlg owner v B c / ((1 + Real.sqrt 5) / 2) := by
  classical
  let φ := (1 + Real.sqrt 5) / 2
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hg : 1 < φ := by
    dsimp [φ]
    nlinarith [Real.sqrt_nonneg 5]
  have hp : 0 < φ := by linarith
  have he : φ * φ = 1 + φ := by dsimp [φ]; nlinarith
  let owner : Fin 2 → Fin 1 := fun _ => 0
  have hG (i : Fin 1) : G owner i = Finset.univ := by
    ext e
    simp [G, Subsingleton.elim (owner e) i]
  let cost (a : Fin 2 → ℝ) : Profile 2 1 := fun _ S => ∑ e ∈ S, a e
  have valid (a : Fin 2 → ℝ) (ha : ∀ e, 0 ≤ a e) :
      InClass (additiveCostClass owner) (cost a) :=
    fun i => ⟨a, ha, fun S => by simp [hG, cost]⟩
  let v := cost ![1, φ] 0
  let c := cost ![1/2, 1/2]
  let d := cost ![1/4, 1]
  have hc : InClass (additiveCostClass owner) c := valid _ (by intro e; fin_cases e <;> norm_num)
  have hd : InClass (additiveCostClass owner) d := valid _ (by intro e; fin_cases e <;> norm_num)
  refine ⟨2, 1, owner, v, ⟨by simp [v, cost], fun S => Finset.sum_nonneg ?_⟩,
    ⟨![1, φ], fun _ => rfl⟩, 1, one_pos, ?_⟩
  · intro e _
    fin_cases e <;> simp [hp.le]
  intro M hM hb
  have hopt (a : Profile 2 1) (S : Finset (Fin 2)) (h : totalCost owner a S ≤ 1) :
      v S ≤ optAlg owner v 1 a := by
    let F := Finset.univ.filter fun T => totalCost owner a T ≤ 1
    have hm : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [optAlg, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
    exact Finset.le_sup' v hm
  have hv1 : 1 + φ ≤ optAlg owner v 1 c := by
    simpa [v, cost] using hopt c {0, 1} (by norm_num [totalCost, hG, c, cost])
  have hv2 : φ ≤ optAlg owner v 1 d := by
    simpa [v, cost] using hopt d {1} (by norm_num [totalCost, hG, d, cost])
  change ∃ a, _ ∧ _ ∧ v (M.alloc a) ≤ optAlg owner v 1 a / φ
  by_cases h1 : v (M.alloc c) ≤ φ
  · exact ⟨c, hc, by linarith, h1.trans ((le_div_iff₀ hp).mpr (he.trans_le hv1))⟩
  by_cases h2 : v (M.alloc d) ≤ 1
  · exact ⟨d, hd, hp.trans_le hv2, h2.trans ((le_div_iff₀ hp).mpr (by simpa using hv2))⟩
  have cases2 (S : Finset (Fin 2)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    revert S
    decide
  have hA : M.alloc c = {0, 1} := by
    rcases cases2 (M.alloc c) with hh | hh | hh | hh <;> simp [hh, v, cost] at h1 ⊢ <;> linarith
  have hB : M.alloc d = {1} := by
    have hbd := hb d hd
    rcases cases2 (M.alloc d) with hh | hh | hh | hh
    · simp [hh, v, cost] at h2
    · simp [hh, v, cost] at h2
    · exact hh
    · norm_num [hh, totalCost, hG, cost, d] at hbd
  have upd (a b : Profile 2 1) : Function.update a 0 (b 0) = b := by
    funext i
    fin_cases i
    simp
  have hcd := hM c hc 0 _ (hd 0)
  have hdc := hM d hd 0 _ (hc 0)
  rw [upd] at hcd hdc
  simp only [DetMech.utility, hA, hB, hG, Finset.inter_univ] at hcd hdc
  norm_num [cost, c, d] at hcd hdc
  linarith
