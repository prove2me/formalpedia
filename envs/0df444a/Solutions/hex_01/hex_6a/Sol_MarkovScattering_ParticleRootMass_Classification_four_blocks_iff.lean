-- Prove2me | solution 1 for MarkovScattering.ParticleRootMass.Classification.four_blocks_iff
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:28:33.41535+00:00
-- url     : https://prove2.me/submissions/6df22dca-e3ae-442b-a7a0-b6c2e0f3170e

import Theorems.hex_ad.hex_18.Thm_MarkovScattering_ParticleRootMass_Classification_readings_separate
import Theorems.hex_08.hex_80.Thm_MarkovScattering_ParticleRootMass_Classification_colour_orbits
import Definitions.hex_78.hex_02.Def_MarkovScattering_D5RestClassification

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
open MarkovScattering.ParticleD5 MarkovScattering.ParticleRootMass MarkovScattering.ParticleRootMass.Classification Matrix
noncomputable section

private theorem swap_involutive : ∀ k x, swapColour k (swapColour k x) = x := by decide

private theorem colour_channel : ∀ k x, channel (swapColour k x).1 = channel x.1 := by decide

private theorem off_diagonal_zero {A : Block} (h : chargesConserved A) {x y : Port} (hne : x ≠ y) :
    A x y = 0 := by
  obtain ⟨k,hk⟩ := not_forall.mp (fun he => hne (readings_separate x y he))
  have hd : (reading x k : ℂ) - (reading y k : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hk)
  ext i j
  change A x y i j = 0
  apply (mul_eq_zero.mp (show ((reading x k : ℂ) - (reading y k : ℂ)) * A x y i j = 0 by
    rw [sub_mul, h x y k i j]; ring)).resolve_left hd

private theorem form_covariant (F : Channel → Mix) :
    chargesConserved (fourBlocks F) ∧ colourCovariant (fourBlocks F) := by
  constructor
  · intro x y k i j
    by_cases h : x = y
    · subst y
      exact mul_comm _ _
    · simp [fourBlocks,h]
  · intro k x y
    have he : swapColour k x = swapColour k y ↔ x = y :=
      ⟨fun h => by simpa only [swap_involutive] using congrArg (swapColour k) h,
       congrArg (swapColour k)⟩
    simp [fourBlocks,he,colour_channel]

theorem solution (A : Block) :
    chargesConserved A ∧ colourCovariant A ↔ ∃! F : Channel → Mix, A = fourBlocks F := by
  constructor
  · rintro ⟨hQ,hC⟩
    let F : Channel → Mix := fun c => A (representative c) (representative c)
    have local_eq (x : Port) : A x x = F (channel x.1) := by
      obtain ⟨k,hk⟩ := (colour_orbits (representative (channel x.1)) x).mp
        (representative_channel _)
      simpa only [hk] using hC k (representative (channel x.1)) (representative (channel x.1))
    have hF : A = fourBlocks F := by
      funext x y
      by_cases h : x = y
      · subst y; simpa [fourBlocks] using local_eq x
      · simpa [fourBlocks,h] using off_diagonal_zero hQ h
    refine ⟨F,hF,?_⟩
    intro G hG
    funext c
    have e := congrFun (congrFun hG (representative c)) (representative c)
    simpa [fourBlocks,representative_channel,F] using e.symm
  · rintro ⟨F,rfl,_⟩
    exact form_covariant F
