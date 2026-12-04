-- Prove2me | Definitions.hex_a2.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSH
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSH
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:20:58.25694+00:00
-- url     : https://prove2.me/theorems/a2093932-2aba-502c-9902-86dc832d83d1
-- title:
--   Haar Sub SH
-- statement:
--   Definitions and structural lemmas for Haar Sub SH, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSH.lean

import Mathlib
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Pointwise
namespace Formalism.L2.S.Pv.HaarSubS
section Abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
end Abs
section Glob
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def HuSub (hD : SDecomp) {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) :
    Subgroup X.B.I.Ginf where
  carrier := Hu X u
  mul_mem' {a b} ha hb := (hD D X u).2.2.2.2.2.2.2.2.2.1 a ha b hb
  one_mem' := (hD D X u).2.2.2.2.2.2.2.2.1
  inv_mem' {a} ha := (hD D X u).2.2.2.2.2.2.2.2.2.2.1 a ha
end Glob
end Formalism.L2.S.Pv.HaarSubS


