-- Prove2me | Definitions.hex_5b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CLocEqOneOfNotOverPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CLocEqOneOfNotOverPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:01.274758+00:00
-- url     : https://prove2.me/theorems/5b0e8487-26e7-5217-b3bb-0c9b7064c68e
-- title:
--   CLoc Eq One Of Not Over Pair
-- statement:
--   Definitions and structural lemmas for CLoc Eq One Of Not Over Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CLocEqOneOfNotOverPair.lean

import Mathlib
import Definitions.hex_2a.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OverPair
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvectorSmallSubFiniteEigenApproxInequalityStatement
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowValAdd
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLattice
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_ab.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAutomorphicOfWeightOfNonzeroFixedFinPartFormStatement
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenFormEqFiniteSumAutRepEigenFormsStatement
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongW Formalism.UG GlobalTheory.DefU GlobalTheory.PRep GlobalTheory.CongSc
namespace GlobalTheory.LadicPair
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
end GlobalTheory.LadicPair
namespace GlobalTheory.LadicPair
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
variable [IsCMField E]
end GlobalTheory.LadicPair
namespace GlobalTheory.LadicPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {l : ℕ} [Fact l.Prime]
end GlobalTheory.LadicPair
namespace GlobalTheory.LadicPair
end GlobalTheory.LadicPair


