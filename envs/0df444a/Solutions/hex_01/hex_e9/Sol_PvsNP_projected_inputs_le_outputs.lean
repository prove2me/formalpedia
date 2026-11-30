-- Prove2me | solution 1 for PvsNP.projected_inputs_le_outputs
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:26:31.670236+00:00
-- url     : https://prove2.me/submissions/3a37d1b8-49e1-4fd3-8535-62bfb1e52875

import Mathlib

set_option autoImplicit false

theorem solution {Run Input Output : Type*}
    [DecidableEq Input] [DecidableEq Output] (family : Finset Run)
    (input : Run → Input) (output : Run → Output)
    (determined : ∀ a ∈ family, ∀ b ∈ family, output a = output b → input a = input b) :
    (family.image input).card ≤ (family.image output).card := by
  classical
  have source : ∀ x : ↥(family.image input), ∃ a ∈ family, input a = x.val :=
    fun x => Finset.mem_image.mp x.property
  choose representative member image using source
  let send (x : ↥(family.image input)) : ↥(family.image output) :=
    ⟨output (representative x), Finset.mem_image.mpr ⟨_, member x, rfl⟩⟩
  have inj : Function.Injective send := by
    intro x y same
    apply Subtype.ext
    exact (image x).symm.trans ((determined _ (member x) _ (member y)
      (congrArg Subtype.val same)).trans (image y))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective send inj

#print axioms solution
