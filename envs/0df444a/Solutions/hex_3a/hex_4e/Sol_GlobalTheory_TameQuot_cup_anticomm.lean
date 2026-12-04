-- Prove2me | solution 1 for GlobalTheory.TameQuot.cup_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:00:06.121727+00:00
-- url     : https://prove2.me/submissions/83886d05-e5b4-4836-9e3c-2824e2ff13aa

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_b7.hex_bc.Thm_GlobalTheory_TameQuot_mk_eq_zero_of_cochain
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
variable (hμ : ∀ g : Dec (F := F) A, cycMod F Ω l n g.1 = 1)
include hμ
omit [IsAlgClosure F Ω]
namespace GlobalTheory.TameQuot
theorem _root_.solution (a b : Z1 (trivDec F A l n)) :
    cupMu F A l n (Submodule.Quotient.mk a) (Submodule.Quotient.mk (toMu hμ b)) =
      -cupMu F A l n (Submodule.Quotient.mk b) (Submodule.Quotient.mk (toMu hμ a)) := by
  rw [eq_neg_iff_add_eq_zero]
  refine ((Submodule.Quotient.mk_add _).symm.trans
    (mk_eq_zero_of_cochain _ (fun g => -(a.1 g * b.1 g)) (a.2.1.mul b.2.1).neg fun g k => ?_))
  have ha : a.1 (g * k) = a.1 g + a.1 k := a.2.2 g k
  have hb : b.1 (g * k) = b.1 g + b.1 k := b.2.2 g k
  rw [muDec_apply hμ, ha, hb, Submodule.coe_add, Pi.add_apply, cupCocycleZ1Z1_apply, cupCocycleZ1Z1_apply,
    muDec_apply hμ, muDec_apply hμ]
  change _ = a.1 g * b.1 k + b.1 g * a.1 k
  ring
end GlobalTheory.TameQuot
