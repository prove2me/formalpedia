-- Prove2me | solution 1 for MIPStarRE.QPBT.restrictedALineDist_eq_map_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T23:38:59.087283+00:00
-- url     : https://prove2.me/submissions/96a3924c-ff1d-4e91-901d-46f4956466fa

-- Generated proof for MIPStarRE.QPBT.restrictedALineDist_eq_map_restrict.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_5e.hex_c6.Def_QPBT_QPBT_Algebra_Lines
import Definitions.hex_47.hex_17.Def_QPBT_QPBT_Combining_Defs
import Definitions.hex_8d.hex_1b.Def_QPBT_QPBT_Combining_Lines_SubLineSupport
import Definitions.hex_fd.hex_32.Def_QPBT_QPBT_Games_CondLinear
import Definitions.hex_6b.hex_c7.Def_QPBT_QPBT_Games_DistributionAux
import Definitions.hex_30.hex_0b.Def_QPBT_QPBT_Observables_LineDefs
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Mathlib
import Theorems.hex_90.hex_9d.Thm_MIPStarRE_QPBT_Distribution_restrict_map
import Theorems.hex_a8.hex_d8.Thm_MIPStarRE_QPBT_ldSeedEvent_positive

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/- Source helpers from QPBT/Combining/Lines/SubLineSupport.lean. -/
/-!
# Generating laws of the restricted line-point distributions

This module rewrites the two restricted line-point laws of
`def:ith-restricted-line` as push-forwards of a single uniformly sampled
low-degree vector conditioned on the coordinate-index fiber of its retained
scalar seed.  In that form the point block, the seed and the direction block
of the sampled vector are visibly the independent generating data of the
restricted law, which is the description used by the sampling procedure of the
sub-line lemma: there the projected pairs are built either from a direction
block inherited from the extended line or from freshly sampled data, and each
is asserted to follow a restricted law.

## References

The generating descriptions support `lem:qld-sublines` in
blueprint `lem:qld-sublines`, whose source is
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`.
The restricted laws themselves are `def:ith-restricted-line`, blueprint lines
1209--1228, paper lines 1038--1048.
-/

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT

noncomputable section

/-! ## The coordinate-index event on a single uniform vector -/







/-! ## Canonical representatives are unchanged by the conditioning maps -/

/-- Two axis-line descriptions with the same seed and the same base agree:
the stored proof of `def:line-representative` invariance is a proposition and
carries no further data.  Blueprint `lem:qld-sublines`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`. -/
theorem lineDesc_axis_congr {L : _root_.MIPStarRE.QPBT.LdParams}
    {b b' : Fin L.m → _root_.MIPStarRE.QPBT.ScalarQ L} {s : _root_.MIPStarRE.QPBT.ScalarQ L} (h : b = b')
    (hb : _root_.MIPStarRE.QPBT.lineRepMap (_root_.MIPStarRE.QPBT.coordinateDirection (_root_.MIPStarRE.QPBT.chiIndex L s)) b = b)
    (hb' : _root_.MIPStarRE.QPBT.lineRepMap (_root_.MIPStarRE.QPBT.coordinateDirection (_root_.MIPStarRE.QPBT.chiIndex L s)) b' = b') :
    _root_.MIPStarRE.QPBT.LineDesc.axis b s hb = _root_.MIPStarRE.QPBT.LineDesc.axis b' s hb' := by
  subst h
  rfl



/-- The axis-line decoder is unchanged by the axis conditioning map: the
canonical representative of `def:line-representative` is idempotent, so
decoding the conditioned vector and decoding the original vector agree.
Blueprint `lem:qld-sublines`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`. -/
theorem aLineDescOf_ldALineCL (L : _root_.MIPStarRE.QPBT.LdParams) (z : _root_.MIPStarRE.QPBT.LdSpace L) :
    _root_.MIPStarRE.QPBT.aLineDescOf L (_root_.MIPStarRE.QPBT.ldALineCL L z) = _root_.MIPStarRE.QPBT.aLineDescOf L z :=
  _root_.MIPStarRE.QPBT.lineDesc_axis_congr (_root_.MIPStarRE.QPBT.lineRepMap_apply_self _ _) _ _



/-! ## Generating laws of the restricted line-point distributions -/





end

end MIPStarRE.QPBT

/-!
# Generating laws of the restricted line-point distributions

This module rewrites the two restricted line-point laws of
`def:ith-restricted-line` as push-forwards of a single uniformly sampled
low-degree vector conditioned on the coordinate-index fiber of its retained
scalar seed.  In that form the point block, the seed and the direction block
of the sampled vector are visibly the independent generating data of the
restricted law, which is the description used by the sampling procedure of the
sub-line lemma: there the projected pairs are built either from a direction
block inherited from the extended line or from freshly sampled data, and each
is asserted to follow a restricted law.

## References

The generating descriptions support `lem:qld-sublines` in
blueprint `lem:qld-sublines`, whose source is
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`.
The restricted laws themselves are `def:ith-restricted-line`, blueprint lines
1209--1228, paper lines 1038--1048.
-/



open scoped BigOperators

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT



/-! ## The coordinate-index event on a single uniform vector -/







/-! ## Canonical representatives are unchanged by the conditioning maps -/









/-! ## Generating laws of the restricted line-point distributions -/

theorem solution (L : _root_.MIPStarRE.QPBT.LdParams) (i : Fin L.m) :
    _root_.MIPStarRE.QPBT.restrictedALineDist L i =
      (_root_.MIPStarRE.QPBT.Distribution.restrict (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L))
          (_root_.MIPStarRE.QPBT.ldSeedEvent L i) (_root_.MIPStarRE.QPBT.ldSeedEvent_positive L i)).map
        (fun z => (_root_.MIPStarRE.QPBT.aLineDescOf L z, _root_.MIPStarRE.QPBT.LdSpace.point z)) := by
  classical
  have hcomp :
      (fun z : _root_.MIPStarRE.QPBT.LdSpace L =>
          (_root_.MIPStarRE.QPBT.aLineDescOf L (_root_.MIPStarRE.QPBT.ldALineCL L z), _root_.MIPStarRE.QPBT.LdSpace.point (_root_.MIPStarRE.QPBT.ldPointCL L z))) =
        fun z : _root_.MIPStarRE.QPBT.LdSpace L => (_root_.MIPStarRE.QPBT.aLineDescOf L z, _root_.MIPStarRE.QPBT.LdSpace.point z) := by
    funext z
    rw [_root_.MIPStarRE.QPBT.aLineDescOf_ldALineCL]
    rfl
  have hpos :
      0 < ∑ sample ∈
          ((_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L)).map
            (fun z => (_root_.MIPStarRE.QPBT.ldALineCL L z, _root_.MIPStarRE.QPBT.ldPointCL L z))).support.filter
              (_root_.MIPStarRE.QPBT.restrictedLineSeedEvent L i),
        ((_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L)).map
          (fun z => (_root_.MIPStarRE.QPBT.ldALineCL L z, _root_.MIPStarRE.QPBT.ldPointCL L z))).weight sample := by
    simpa only [_root_.MIPStarRE.QPBT.clDistribution] using _root_.MIPStarRE.QPBT.restrictedALineSeedEvent_positive L i
  unfold _root_.MIPStarRE.QPBT.restrictedALineDist _root_.MIPStarRE.QPBT.restrictedALinePreDist _root_.MIPStarRE.QPBT.clDistribution
  rw [_root_.MIPStarRE.QPBT.Distribution.restrict_map (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (_root_.MIPStarRE.QPBT.LdSpace L))
      (fun z => (_root_.MIPStarRE.QPBT.ldALineCL L z, _root_.MIPStarRE.QPBT.ldPointCL L z))
      (_root_.MIPStarRE.QPBT.restrictedLineSeedEvent L i) (_root_.MIPStarRE.QPBT.ldSeedEvent L i) (fun _ => Iff.rfl)
      hpos (_root_.MIPStarRE.QPBT.ldSeedEvent_positive L i),
    _root_.MIPStarRE.QPBT.Distribution.map_map]
  exact congrArg _ hcomp
