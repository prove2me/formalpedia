-- Prove2me | Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:36:42.307058+00:00
-- url     : https://prove2.me/theorems/f5ed6081-9814-5a31-9eeb-ce2e56a0d932
-- title:
--   Herm Form Shifted Vector Zero
-- statement:
--   Definitions and structural lemmas for Herm Form Shifted Vector Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Adjust
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
def IsDual0 (g : Fin D.R.rS → (VS D).V) : Prop :=
  ∀ a b, (VS D).hT (F0.e a) (g b) = if a = b then 1 else 0
def AggOK (Λ : Submodule (𝓞 D.host.E) (VS D).V) (g : Fin D.R.rS → (VS D).V) : Prop :=
  ∀ v ∈ Λ, ycL F0 g v ∈ Λ
variable {F0}
end Adjust
def RowDualFrame : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → ∃ g : Fin D.R.rS → (VS D).V, IsDual0 F0 g ∧ AggOK F0 Λ g
def RowZUnit : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Tn u)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → ∃ l0 ∈ Λ, l0 ∈ perpS (VS D) F0.X ∧ (VS D).hT l0 F0.z = 1
def TraceOne : Prop :=
  ∀ D : D7, ∃ t : 𝓞 D.host.E, (t : D.host.E) + star (t : D.host.E) = 1
section Assembly
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
def gz (g : Fin D.R.rS → (VS D).V) (l0 : (VS D).V) : Fin D.R.rS → (VS D).V :=
  fun b => g b - (VS D).hT F0.z (g b) • l0
def giso (F0 : FlagG (VS D) D.R.rS T) (g : Fin D.R.rS → (VS D).V) (t : D.host.E) : Fin D.R.rS → (VS D).V :=
  fun b => g b - t • xcL F0 g (g b)
end Assembly
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW


