-- Prove2me | solution 1 for GlobalTheory.HeckeGal.infDiag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:18.334201+00:00
-- url     : https://prove2.me/submissions/841944d0-4822-469f-96fa-4d56979cdb13

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceEqOfContEmbCompEq
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.HeckeGal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HeckeGal
theorem _root_.solution (k : Eˣ) :
    infDiag k = inlInf E (Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom k) := by
  classical
  have h : ∀ y : (InfiniteAdeleRing E)ˣ, inlInf E y = ∏ w : InfinitePlace E,
      infIdele E w (Units.map (Pi.evalMonoidHom (fun w : InfinitePlace E => w.Completion) w) y) := by
    intro y
    have : y = ∏ w : InfinitePlace E, (Units.map (MonoidHom.mulSingle (fun w : InfinitePlace E => w.Completion) w)
        (Units.map (Pi.evalMonoidHom (fun w : InfinitePlace E => w.Completion) w) y) : (InfiniteAdeleRing E)ˣ) := by
      apply Units.ext
      rw [Units.coe_prod]
      exact (Finset.univ_prod_mulSingle (y : InfiniteAdeleRing E)).symm
    exact (congrArg (inlInf E) this).trans (map_prod (inlInf E) _ _)
  rw [h, infDiag, MonoidHom.finsetProd_apply]
  rfl
end GlobalTheory.HeckeGal
