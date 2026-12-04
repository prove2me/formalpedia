-- Prove2me | Definitions.hex_d5.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalL2AllOfDictionary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T19:13:17.609423+00:00
-- url     : https://prove2.me/theorems/d5bf126c-0953-531b-9234-064cd423a7c4
-- title:
--   Local L2 All Of Dictionary
-- statement:
--   Definitions and structural lemmas for Local L2 All Of Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalL2AllOfDictionary.lean

import Mathlib
import Definitions.hex_c1.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorCR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
namespace Formalism.L2.SG.Pf.LocF
section Weil
variable {G : Type} [Group G] [MeasurableSpace G]
end Weil
section Tr
open Classical Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
end Tr
section L2Step
open Classical Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WuDec
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
def SDict (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau) : Prop :=
  ∀ γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)),
    Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) γ ∈ Formalism.QuantumDeterminants.Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ) ↔
      γ ∈ NHloc X u (vOf X τ)
def SDictAll : Prop := ∀ (D : D7) (X : HidaSetting D) (θ : ℝ) (C : Choice X θ) u τ, SDict C u τ
end L2Step
end Formalism.L2.SG.Pf.LocF


