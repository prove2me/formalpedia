-- Prove2me | Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:52:40.558668+00:00
-- url     : https://prove2.me/theorems/3ffc673d-19b5-53e2-b813-d41c28449966
-- title:
--   Congruence No Kernel Of Level Zero Identities
-- statement:
--   Definitions and structural lemmas for Congruence No Kernel Of Level Zero Identities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/CongruenceNoKernelOfLevelZeroIdentities.lean

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
section UnramifiedDiagonal
variable (D : D7) (u : D.what₂.Word)
def DiamondCommutesLevelZero : Prop :=
  ∀ v v' (a : ((D.mem u).A.Fv v')ˣ), ∀ φ ∈ (D.fm u).Fi 0,
    dia D u 0 v' a (Uop D u 0 v φ) = Uop D u 0 v (dia D u 0 v' a φ) ∧
    dia D u 0 v' a (Dop D u 0 v φ) = Dop D u 0 v (dia D u 0 v' a φ)
def TraceDiamondInvariantLevelZero : Prop :=
  ∀ v (a : ((D.mem u).A.Fv v)ˣ), ∀ φ ∈ (D.fm u).Fi 0, trp D u 0 v (dia D u 0 v a φ) = trp D u 0 v φ
def DUFormulaLevelZero : Prop :=
  ∀ v, ∀ φ ∈ (D.fm u).Fi 0, Dop D u 0 v (Uop D u 0 v φ) =
    ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 1) • φ - ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 2) • Nm D u 0 v φ
      + ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 2) • trp D u 0 v φ
variable {D u}
end UnramifiedDiagonal
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end


