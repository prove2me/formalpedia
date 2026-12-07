-- Prove2me | Definitions.hex_5f.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_SumOfOfFn
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_SumOfOfFn
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:48.070053+00:00
-- url     : https://prove2.me/theorems/5feeb43e-d391-57e4-91b3-cd870c4698e7
-- title:
--   Sum Of Of Fn
-- statement:
--   Definitions and structural lemmas for Sum Of Of Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/SumOfOfFn.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_6e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompL
import Definitions.hex_d5.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsCovByRelJacD
import Definitions.hex_98.hex_04.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FFirstProd
import Definitions.hex_0c.hex_d0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedTimesZ
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FSsEmb
import Definitions.hex_13.hex_5c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FZfirst
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open GlobalTheory.Parabolic (Embeds)
open GlobalTheory.ProdFlatten
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def EB {n : ℕ} (A C : BR k n) : Prop := Embeds A.ρ C.ρ
attribute [irreducible] EB
def PE {p q : ℕ} (x : Fin p → IrrGL k) (y : Fin q → IrrGL k) : Prop :=
  ∑ a, (x a).1 = ∑ a, (y a).1 ∧
    ∀ (N : ℕ) (hx : ∑ a, (x a).1 = N) (hy : ∑ a, (y a).1 = N), EB (pr x hx) (pr y hy)
end


