-- Prove2me | Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:25:26.348419+00:00
-- url     : https://prove2.me/theorems/455410d2-6710-57db-b4bc-c8e1ec992dd9
-- title:
--   Adic Completion Congruence Subgroups Open Compact Smal
-- statement:
--   Definitions and structural lemmas for Adic Completion Congruence Subgroups Open Compact Smal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
abbrev cong (t : w.adicCompletionIntegers E) : Subgroup (GL (Fin a) (w.adicCompletion E)) :=
  (Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {t}))).ker.map
    (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)))
variable {w a}
end GlobalTheory.CongOpenSmall
namespace GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
end GlobalTheory.CongOpenSmall
namespace GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
end GlobalTheory.CongOpenSmall
namespace GlobalTheory.CongOpenSmall
end GlobalTheory.CongOpenSmall


