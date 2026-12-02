-- Prove2me | solution 1 for GlobalTheory.BlockSum.hasRelCompl_single
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:58:25.720524+00:00
-- url     : https://prove2.me/submissions/7d2c09a4-f741-4e2a-8ac0-2e2b5cf109b6

import Definitions.hex_4e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableComplActK
set_option autoImplicit false
open GlobalTheory.BlockSum
variable {K : Type} [Field K] {Γ : Type} {ι : Type} [DecidableEq ι]
  {n : Type} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 1000000 in
theorem solution (ρ : Γ → ι → Matrix n n K) (b : ι) (hb : BlockHasCompl ρ b) :
    HasRelCompl (blockAct ρ) (blockSub ({b} : Set ι) : Submodule K (ι → n → K)) := by
  classical
  intro W hW hWY
  let E : (ι → n → K) →ₗ[K] (n → K) := LinearMap.proj b
  let S : Submodule K (n → K) := W.map E
  have hS : ∀ γ, ∀ y ∈ S, (ρ γ b).mulVec y ∈ S := by
    intro γ y hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨blockAct ρ γ v, hW γ v hv, rfl⟩
  obtain ⟨D, hD, hSD⟩ := hb S hS
  let Y : Submodule K (ι → n → K) := blockSub ({b} : Set ι)
  let C : Submodule K (ι → n → K) := Y ⊓ D.comap E
  have hYstable : StableUnder (blockAct ρ) Y := by
    intro γ v hv c hc
    change (ρ γ c).mulVec (v c) = 0
    rw [hv c hc, Matrix.mulVec_zero]
  have hCstable : StableUnder (blockAct ρ) C := by
    intro γ v hv
    refine ⟨hYstable γ v hv.1, ?_⟩
    change (ρ γ b).mulVec (v b) ∈ D
    exact hD γ (v b) hv.2
  refine ⟨C, hCstable, inf_le_left, ?_, ?_⟩
  · apply le_antisymm
    · intro v hv
      have hvS : E v ∈ S := ⟨v, hv.1, rfl⟩
      have hvD : E v ∈ D := hv.2.2
      have hz : E v = 0 := by
        have hh : E v ∈ S ⊓ D := ⟨hvS, hvD⟩
        rw [hSD.inf_eq_bot] at hh
        exact hh
      change v = 0
      ext c i
      by_cases hcb : c = b
      · subst c
        exact congrFun hz i
      · have hvc : v c = 0 := (hWY hv.1) c (by simpa using hcb)
        exact congrFun hvc i
    · exact bot_le
  · apply le_antisymm
    · exact sup_le hWY inf_le_left
    · intro v hv
      have hvtop : E v ∈ S ⊔ D := by rw [hSD.sup_eq_top]; trivial
      obtain ⟨s, hs, d, hd, hsd⟩ := Submodule.mem_sup.mp hvtop
      obtain ⟨w, hw, hws⟩ := hs
      have hwY : w ∈ Y := hWY hw
      have hdiff : v - w ∈ C := by
        refine ⟨Y.sub_mem hv hwY, ?_⟩
        change E (v - w) ∈ D
        rw [map_sub, hws]
        have he : E v - s = d := by rw [← hsd]; abel
        rw [he]
        exact hd
      have hin : w + (v - w) ∈ W ⊔ C := Submodule.add_mem_sup hw hdiff
      convert hin using 1 <;> abel
