-- Prove2me | Definitions.hex_dd.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_OrdIrr
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_OrdIrr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T19:15:56.123498+00:00
-- url     : https://prove2.me/theorems/dd1a5517-2cbc-5a09-a492-00acc8c08b92
-- title:
--   Ord Irr
-- statement:
--   Definitions and structural lemmas for Ord Irr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/OrdIrr.lean

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_ac.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_OrdAbove
import Definitions.hex_84.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AlgOfCyc
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_RealExistenceFromPublished
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowN
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPowHeckeCharUnramifiedEverywhere
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_7a.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HomOr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af
open scoped Matrix
namespace UpperTheory.V.Sd
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
end UpperTheory.V.Sd


