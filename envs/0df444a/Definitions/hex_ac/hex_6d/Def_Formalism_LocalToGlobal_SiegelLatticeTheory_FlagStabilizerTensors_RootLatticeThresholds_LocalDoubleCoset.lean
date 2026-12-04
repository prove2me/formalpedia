-- Prove2me | Definitions.hex_ac.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalDoubleCoset
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalDoubleCoset
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:40:00.836703+00:00
-- url     : https://prove2.me/theorems/ac6deb22-7c80-5849-b824-d721be61eb33
-- title:
--   Local Double Coset
-- statement:
--   Definitions and structural lemmas for Local Double Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocalDoubleCoset.lean

import Mathlib
import Definitions.hex_47.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinJF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.Pf.LocalDoubleCoset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def Move {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) (γ γ' : Formalism.MainNotions.S.MatKR k r) : Prop :=
  ∃ n ∈ Formalism.QuantumDeterminants.Nset k r, ∃ s ∈ Formalism.QuantumDeterminants.UWset k r z, ∃ s' ∈ Formalism.QuantumDeterminants.UWset k r z', ∃ n' ∈ Formalism.QuantumDeterminants.Nset k r,
    γ' = (s * n) * γ * (n' * s')
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} (hI : SIso D.s (sOf hF)) {θ : ℝ} (C : Choice X θ)
  (hB : WuBessel C) (u u' : D.what₂.Word)
def JMove : Prop :=
  ∀ (τ : D.what₂.Tau) (γ γ' : Formalism.MainNotions.S.MatKR D.R.k D.R.rS) (ν ν' : Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)),
    Move (locW C u u' τ).z (locW C u u' τ).z' γ γ' → (∃ p, RelPt D (locW C u u' τ).z (locW C u u' τ).z' γ p) →
    RMeas D (locW C u u' τ) γ 1 ν → RMeas D (locW C u u' τ) γ' 1 ν' →
    hsNormSq ((locS hB u u' τ).J ν' γ') = hsNormSq ((locS hB u u' τ).J ν γ)
def DecR : Prop :=
  ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t → ∀ τ,
    Move (locW C u u' τ).z (locW C u u' τ).z'
      (Formalism.L2.SG.Pf.JointAmplitudePoints.gamP C u u' (Formalism.L2.SG.Pf.AmpWinJF.wt hI t) τ) (Formalism.L2.SG.LoopTerm.gamR hI C t τ) ∧
    ∃ p, RelPt D (locW C u u' τ).z (locW C u u' τ).z'
      (Formalism.L2.SG.Pf.JointAmplitudePoints.gamP C u u' (Formalism.L2.SG.Pf.AmpWinJF.wt hI t) τ) p
def RMeasExT : Prop :=
  ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t → ∀ τ,
    ∃ ν, RMeas D (locW C u u' τ) (Formalism.L2.SG.Pf.JointAmplitudePoints.gamP C u u' (Formalism.L2.SG.Pf.AmpWinJF.wt hI t) τ) 1 ν
end Formalism.L2.SG.Pf.LocalDoubleCoset


