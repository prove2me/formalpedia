-- Prove2me | Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:13:20.891233+00:00
-- url     : https://prove2.me/theorems/0ff8c031-42bf-5c8b-adf4-c40c99662f44
-- title:
--   RCocompact Pf Approx
-- statement:
--   Definitions and structural lemmas for RCocompact Pf Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfApprox.lean

import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_58.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfKer
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
namespace Formalism.L2.SG.TermOp.Vanish
def RatSolApprox : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (G G' : Matrix (Kap X) (Kap X) X.B.I.E) (k N : ℕ), 1 ≤ N →
    ∃ C : ℝ, ∀ P : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ,
      (∀ v, InPat (lvk X) k (P v) ∧ InPat (lvk X) 1 (G'.map (X.B.I.φ v) * P v * G.map (X.B.I.φ v))) →
      ∃ Y0 : Matrix (Kap X) (Kap X) X.B.I.E, InPat (lvk X) k Y0 ∧ InPat (lvk X) 1 (G' * Y0 * G) ∧
        (∃ A : Matrix (Kap X) (Kap X) (𝓞 X.B.I.E), Y0 = (N : X.B.I.E) • A.map (fun a => (a : X.B.I.E))) ∧
        ∀ v i j, ‖(Y0.map (X.B.I.φ v) - P v) i j‖ ≤ C
def JBDenom : Prop :=
  ∀ (D : D7) (X : HidaSetting D), ∃ c : ℕ, 1 ≤ c ∧ ∃ B B' : Matrix (Kap X) (Kap X) (𝓞 X.B.I.E),
    (c : X.B.I.E) • JB X = B.map (fun a => (a : X.B.I.E)) ∧ (c : X.B.I.E) • JB' X = B'.map (fun a => (a : X.B.I.E))
section SlopeTestRemainingChoices
variable {D : D7} (X : HidaSetting D)
end SlopeTestRemainingChoices
section Bounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Bounds
section Proj
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] [StarRing K] [Invertible (2 : K)]
end Proj
end Formalism.L2.SG.TermOp.Vanish


