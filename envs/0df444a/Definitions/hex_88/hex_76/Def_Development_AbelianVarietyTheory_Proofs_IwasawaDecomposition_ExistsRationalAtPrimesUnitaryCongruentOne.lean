-- Prove2me | Definitions.hex_88.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalAtPrimesUnitaryCongruentOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalAtPrimesUnitaryCongruentOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T05:27:02.313626+00:00
-- url     : https://prove2.me/theorems/8876788e-649d-5631-9acb-4d532334cbf9
-- title:
--   Exists Rational At Primes Unitary Congruent One
-- statement:
--   Definitions and structural lemmas for Exists Rational At Primes Unitary Congruent One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRationalAtPrimesUnitaryCongruentOne.lean

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
noncomputable section
namespace GlobalTheory.SeeSaw.TwLev.GlueApprox
section Local
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] {v : Valuation k Γ} {n : ℕ}
end Local
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] (hc : CMData F E)
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
end Main
end GlobalTheory.SeeSaw.TwLev.GlueApprox


