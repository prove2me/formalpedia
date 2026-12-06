-- Prove2me | solution 1 for GlobalTheory.SBRestrProd.eventually_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:21.358984+00:00
-- url     : https://prove2.me/submissions/f0835dda-334a-4565-bd99-932c67461e14

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBRestrProd
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SBRestrProd
theorem _root_.solution (d : 𝓞 F) (a : κ → Af F) : ∀ᶠ v : Pl F in cofinite,
    algebraMap F (Fv F v) ((d : F)⁻¹) ∈ v.adicCompletionIntegers F ∧
      ∀ i, evalV F v (a i) ∈ v.adicCompletionIntegers F :=
  (algebraMap F (Af F) ((d : F)⁻¹)).2.and (Filter.eventually_all.2 fun i => (a i).2)
end GlobalTheory.SBRestrProd
