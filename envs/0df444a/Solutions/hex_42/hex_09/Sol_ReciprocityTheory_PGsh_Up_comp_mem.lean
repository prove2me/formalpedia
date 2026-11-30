-- Prove2me | solution 1 for ReciprocityTheory.PGsh.Up.comp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T15:55:52.556801+00:00
-- url     : https://prove2.me/submissions/901d0a26-4391-469f-b037-feb80fab1bd4

import Definitions.hex_15.hex_c4.Def_ReciprocityTheory_DualLattices_EmbeddingSeparatingGroupStatement
import Definitions.hex_71.hex_d0.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLengthOfLengthEigenLengthProduct
import Definitions.hex_38.hex_39.Def_ReciprocityTheory_DualLattices_ExistsReductionOfCoordinateCombination
import Theorems.hex_e4.hex_78.Thm_ReciprocityTheory_PGsh_Up_red_mulVec
import Theorems.hex_9c.hex_f4.Thm_ReciprocityTheory_PGsh_Up_red_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R}
namespace ReciprocityTheory.PGsh.Up
theorem _root_.solution (H : HodgeTateDatum p g v R O σ cp) (a : O) {f : Nb p g → C} (hf : f ∈ H.AA.carrier) :
    (fun y => f (nbAct H a y)) ∈ H.AA.carrier := by
  obtain ⟨f', hf', hf'e⟩ := H.h3 a f hf
  have hfun : (fun y => f (nbAct H a y)) = f' := by
    funext y
    obtain ⟨t, rfl⟩ := red_surj y
    rw [hf'e, red_mulVec]
  rw [hfun]
  exact hf'
end ReciprocityTheory.PGsh.Up
