-- Prove2me | Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:09:21.168179+00:00
-- url     : https://prove2.me/theorems/6b3f6a45-f662-50b6-a1f9-b04c4b804f5a
-- title:
--   Carrier Joint Quot St VGeo
-- statement:
--   Definitions and structural lemmas for Carrier Joint Quot St VGeo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
section Tri
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Tri
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def extC (w : Point D.host.E (D.R.rS + 1)) (c : FreeE w → ℂ) (a b : Fin (D.R.rS + 1)) : ℂ :=
  if h : a < b ∧ blkOf w.1 a.1 = blkOf w.1 b.1 then c ⟨(a, b), h⟩ else 0
def coordMul (w : Point D.host.E (D.R.rS + 1)) (c d : FreeE w → ℂ) : FreeE w → ℂ :=
  fun p => c p + d p + ∑ m, extC w c p.1.1 m * extC w d m p.1.2
def gapE (w : Point D.host.E (D.R.rS + 1)) (p : FreeE w) : ℕ := p.1.2.val - p.1.1.val
def StVLaw (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ w, OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F,
    ∀ y ∈ StV X u u' (gamW X u u' w) v, ∀ y' ∈ StV X u u' (gamW X u u' w) v,
      stCoordV X u' w (gamW X u u' w) v (y * y') =
        coordMul w (stCoordV X u' w (gamW X u u' w) v y) (stCoordV X u' w (gamW X u u' w) v y')
section LawLoc
variable {n r : ℕ} (ε : Fin n → Bool)
end LawLoc
def StVChart (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ w, OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F,
    ∃ φ : (FreeE w → ℂ) → Formalism.REAL.UJ (X.B.I.ε v), Continuous φ ∧
      (∀ c, φ c ∈ StV X u u' (gamW X u u' w) v) ∧
      (∀ y ∈ StV X u u' (gamW X u u' w) v, φ (stCoordV X u' w (gamW X u u' w) v y) = y) ∧
      (∀ c, stCoordV X u' w (gamW X u u' w) v (φ c) = c)
def StVKer (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ w, OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F, ∀ y ∈ StV X u u' (gamW X u u' w) v,
    stCoordV X u' w (gamW X u u' w) v y = 0 → y = 1
def StVSec (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ w, OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F,
    ∃ φ : (FreeE w → ℂ) → Formalism.REAL.UJ (X.B.I.ε v), Continuous φ ∧
      (∀ c, φ c ∈ StV X u u' (gamW X u u' w) v) ∧ (∀ c, stCoordV X u' w (gamW X u u' w) v (φ c) = c)
end Formalism.L2.SG.Pf.Carrier.JointQuot


