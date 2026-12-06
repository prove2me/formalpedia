-- Prove2me | Definitions.hex_d2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_NullBotOrTop
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_NullBotOrTop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:39:56.901862+00:00
-- url     : https://prove2.me/theorems/d23e8395-8844-58da-b5e3-77f6a3063a6e
-- title:
--   Null Bot Or Top
-- statement:
--   Definitions and structural lemmas for Null Bot Or Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/NullBotOrTop.lean

import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
namespace UpperTheory.V.Z.Coh.FiniteTypesComponentExistence
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def types (π : CuspSub E a) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W) :
    Submodule ℂ π.V where
  carrier := {ψ | ∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k ψ.1).1 g) ∈ AutFin.coeffSpan ρ}
  add_mem' := fun hx hy g => add_mem (hx g) (hy g)
  zero_mem' := fun _ => zero_mem _
  smul_mem' := fun c _ hx g => Submodule.smul_mem _ c (hx g)
end UpperTheory.V.Z.Coh.FiniteTypesComponentExistence


