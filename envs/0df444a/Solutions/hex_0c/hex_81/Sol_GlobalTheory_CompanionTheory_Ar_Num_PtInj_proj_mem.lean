-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtInj.proj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:11:21.136954+00:00
-- url     : https://prove2.me/submissions/47e5128f-f9e6-40af-be4e-5833f395741c

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_d5.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_proj_eq_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
  [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtInj
theorem _root_.solution (T : AddSubgroup (N → C)) (χ : MulChar F R) {u : R}
    (hu : algebraMap R C u = (Fintype.card Fˣ : C)⁻¹)
    (hR : ∀ r : R, ∀ g ∈ T, (fun x => algebraMap R C r * g x) ∈ T)
    (hF : ∀ a : F, ∀ g ∈ T, (fun x => g (a • x)) ∈ T) {g : N → C} (hg : g ∈ T) : proj χ g ∈ T := by
  rw [proj_eq_sum χ hu]
  exact T.sum_mem fun a _ => hR _ _ (hF _ _ hg)
end GlobalTheory.CompanionTheory.Ar.Num.PtInj
