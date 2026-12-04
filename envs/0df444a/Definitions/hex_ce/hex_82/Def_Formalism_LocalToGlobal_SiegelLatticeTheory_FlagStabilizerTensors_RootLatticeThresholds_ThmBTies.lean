-- Prove2me | Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:29:48.329949+00:00
-- url     : https://prove2.me/theorems/ce82b8ba-36d0-5254-ac2e-dcc64c6f58c7
-- title:
--   Thm BTies
-- statement:
--   Definitions and structural lemmas for Thm BTies, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lists
def oprod {X : Type*} (G : ℕ → X × ℕ → ℝ) : ℕ → List (X × ℕ) → ℝ
  | _, [] => 1
  | a, b :: L => G (a + b.2) b * oprod G (a + b.2) L
end Lists
section Weights
variable (k r : ℕ) (T T' : ℝ)
def pW (L : List (ℂ × ℕ)) : ℝ := (L.map fun b => ‖b.1‖ ^ (2 * b.2)).prod
def gW : List (ℂ × ℕ) → ℝ
  | [] => 1
  | [b] => if b.2 = 1 then Complex.normSq b.1 - T * T' else ‖b.1‖ ^ (2 * b.2)
  | b :: c :: L => ‖b.1‖ ^ (2 * b.2) * gW (c :: L)
def eG (j : ℕ) (b : ℂ × ℕ) : ℝ := ‖b.1‖ ^ (2 * b.2 * (2 * (r + 1 - j) + b.2 - 1))
end Weights
section Minors
end Minors
section Rat
variable (D : D7)
end Rat
section Weight
variable (D : D7)
end Weight
section Joint
variable (D : D7)
end Joint
end Formalism.L2.SG.Pf.OrderedProducts
namespace Formalism.L2.SG.Pf
end Formalism.L2.SG.Pf


