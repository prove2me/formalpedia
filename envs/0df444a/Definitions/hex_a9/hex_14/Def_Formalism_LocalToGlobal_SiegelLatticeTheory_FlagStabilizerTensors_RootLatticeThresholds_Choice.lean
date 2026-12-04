-- Prove2me | Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:17:47.244367+00:00
-- url     : https://prove2.me/theorems/a914f604-509a-5bc3-a5c0-586f244f0f39
-- title:
--   Choice
-- statement:
--   Definitions and structural lemmas for Choice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
set_option linter.unusedVariables false
namespace Formalism.L2.SG.Pf.Choice
variable {k r : ℕ}
def aff (A B : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (m : Mt k r) : Mt k r := A * Matrix.of m * B
section Frame
open Formalism.L2.SG.HidaSetting
end Frame
section Low
open Formalism.MainNotions.S
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Low
section Y
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
end Y
section Exist
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
variable {D : D7} (X : HidaSetting D)
end Exist
end Formalism.L2.SG.Pf.Choice
namespace Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Choice
section Tor
open Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants.GBasic
variable {k r : ℕ}
def tE (μ : ℂ) (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ :=
  if i.val < r then μ ^ (r - i.val) else if r + k < i.val then (star (μ ^ (r - (2 * r + k - i.val))))⁻¹ else 1
end Tor
end Formalism.L2.SG.Pf.Choice
namespace Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Choice
section Cols
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
end Cols
section Cols2
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
end Cols2
section Cols3
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
variable {D : D7} (X : HidaSetting D)
end Cols3
end Formalism.L2.SG.Pf.Choice
namespace Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Choice
section Psi
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
variable {D : D7} (X : HidaSetting D)
end Psi
end Formalism.L2.SG.Pf.Choice
namespace Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Choice
section DSConj
open Formalism.MainNotions.S
open scoped InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def isoOf {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hrep : IsURepOn (UJset ε) σ)
    {h : Matrix (Fin n) (Fin n) ℂ} (hh : Formalism.REAL.inUJ ε h) : H →ₗᵢ[ℂ] H :=
  ⟨(σ h : H →ₗ[ℂ] H), fun v => hrep.2.1 h hh v⟩
end DSConj
section DSTr
open Formalism.MainNotions.S
variable {k r : ℕ}
end DSTr
end Formalism.L2.SG.Pf.Choice
namespace Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.Choice
end Formalism.L2.SG.Pf.Choice


