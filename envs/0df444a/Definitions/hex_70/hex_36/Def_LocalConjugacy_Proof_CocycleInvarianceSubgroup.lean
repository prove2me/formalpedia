-- Prove2me | Definitions.hex_70.hex_36.Def_LocalConjugacy_Proof_CocycleInvarianceSubgroup
-- name    : LocalConjugacy_Proof_CocycleInvarianceSubgroup
-- status  : Definition
-- author  : @burkh4rt
-- created : 2026-09-30T15:21:04.894288+00:00
-- url     : https://prove2.me/theorems/7036d3bd-4ae4-47ed-a206-6d642c58536b
-- title:
--   The subgroup preserving a cocycle class
-- statement:
--   The subgroup of ambient elements under which a cocycle class is stable. Its subgroup structure records closure of the stability condition under multiplication and inversion.
-- source:
--   Michael C. Burkhart, Local conjugacy in prosolvable groups, https://arxiv.org/abs/2609.37678; supporting formalization interface.

import Mathlib
import Definitions.hex_9a.hex_ed.Def_LocalConjugacy_Groups
import Definitions.hex_f8.hex_a3.Def_LocalConjugacy_Cohomology
import Definitions.hex_47.hex_bf.Def_LocalConjugacy_Examples
import Definitions.hex_64.hex_bc.Def_LocalConjugacy_Proof_Definitions
import Definitions.hex_49.hex_04.Def_LocalConjugacy_Proof_Bridges
import Definitions.hex_e2.hex_f6.Def_LocalConjugacy_Proof_Counterexamples_Heisenberg
import Definitions.hex_23.hex_a6.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergStructure
import Definitions.hex_e1.hex_0d.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergSupersolvable
import Definitions.hex_15.hex_fc.Def_LocalConjugacy_Proof_ConcreteGroups
import Definitions.hex_e5.hex_cc.Def_LocalConjugacy_Targets
import Definitions.hex_bd.hex_e8.Def_LocalConjugacy_Proof_Compactness
import Definitions.hex_9b.hex_c3.Def_LocalConjugacy_Proof_ProfiniteSylow
import Definitions.hex_00.hex_4d.Def_LocalConjugacy_Proof_StructuralImages
import Definitions.hex_dd.hex_91.Def_LocalConjugacy_Proof_FiniteAbelianCohomology
import Definitions.hex_d4.hex_ca.Def_LocalConjugacy_Proof_AbelianComplement
import Definitions.hex_49.hex_2f.Def_LocalConjugacy_Proof_QuotientReduction
import Definitions.hex_f4.hex_48.Def_LocalConjugacy_Proof_Cohomology
import Definitions.hex_16.hex_76.Def_LocalConjugacy_Proof_InvariantRestriction
import Definitions.hex_5c.hex_d7.Def_LocalConjugacy_Proof_CocycleActions
import Definitions.hex_2e.hex_5c.Def_LocalConjugacy_Proof_CoprimeCohomology
import Definitions.hex_ed.hex_3a.Def_LocalConjugacy_Proof_CocycleDescent

/-! Supporting definitions and the structural proofs required by their types and values. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

variable {J N : Type*} [Group J] [Group N]
  [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace N] [IsTopologicalGroup N]
  [MulDistribMulAction J N] [ContinuousSMul J N]
  {K : Subgroup J} [K.Normal]

/-- The stabilizer of the cohomology class under twisting. -/
def cocycleInvarianceSubgroup (f : Cocycle (N := N) K) : Subgroup J where
  carrier := {j | Cohomologous f (twistCocycle f j)}
  one_mem' := by
    change Cohomologous f (twistCocycle f 1)
    rw [twist_one]
    exact cohomologous_refl f
  mul_mem' := by
    intro a b ha hb
    change Cohomologous f (twistCocycle f (a * b))
    rw [twist_mul]
    exact cohomologous_trans ha (twist_cohomologous hb a)
  inv_mem' := by
    intro a ha
    have h := twist_cohomologous ha a⁻¹
    rw [← twist_mul, inv_mul_cancel, twist_one] at h
    exact cohomologous_symm h





end LocalConjugacy

end LocalConjugacy.Proof

end


