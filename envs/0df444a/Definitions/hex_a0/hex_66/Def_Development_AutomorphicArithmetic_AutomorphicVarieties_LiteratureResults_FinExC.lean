-- Prove2me | Definitions.hex_a0.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_FinExC
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_FinExC
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:45:51.003998+00:00
-- url     : https://prove2.me/theorems/a066c815-6570-5c91-84ad-cbd42fd3900a
-- title:
--   Fin Ex C
-- statement:
--   Definitions and structural lemmas for Fin Ex C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/FinExC.lean

import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_ae.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_SignAntidiagonal_smul_mem__5661bbd89423
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix GlobalTheory.PRep GlobalTheory.Published GlobalTheory.CuspRep.LocEx
namespace UpperTheory.V.Lit.ConditionalFiniteTypesComponentExistence
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def types (π : CuspSub E a) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W) :
    Submodule ℂ π.V where
  carrier := {ψ | ∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k ψ.1).1 g) ∈ AutFin.coeffSpan ρ}
  add_mem' := fun hx hy g => add_mem (hx g) (hy g)
  zero_mem' := fun _ => zero_mem _
  smul_mem' := fun c _ hx g => Submodule.smul_mem _ c (hx g)
end UpperTheory.V.Lit.ConditionalFiniteTypesComponentExistence


