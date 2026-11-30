-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.sq_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:30.436899+00:00
-- url     : https://prove2.me/submissions/edbd728f-00aa-4748-b373-777c83a4dc19

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_31.hex_59.Thm_ReciprocityTheory_PGsh_Up_PullbackHopfOrder_sqIdeal_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution {M : Submodule R (N → C)} (hF : FStable F M) (a : F) {g : N → C}
    (hg : g ∈ sqIdeal (augIdeal M)) : (fun x => g (a • x)) ∈ sqIdeal (augIdeal M) := by
  refine PullbackHopfOrder.sqIdeal_le (LinearMap.funLeft R C fun x : N => a • x) (fun _ _ => rfl) ?_ hg
  rintro f ⟨hf, hf0⟩
  refine ⟨hF a f hf, ?_⟩
  show f (a • 0) = 0
  rw [smul_zero]
  exact hf0
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
