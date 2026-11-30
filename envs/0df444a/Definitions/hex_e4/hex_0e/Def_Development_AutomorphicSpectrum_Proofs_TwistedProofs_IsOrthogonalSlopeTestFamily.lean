-- Prove2me | Definitions.hex_e4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_IsOrthogonalSlopeTestFamily
-- name    : Development_AutomorphicSpectrum_Proofs_TwistedProofs_IsOrthogonalSlopeTestFamily
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:01:50.274924+00:00
-- url     : https://prove2.me/theorems/e40e20d2-148d-5fcb-8cd7-1e881772db03
-- title:
--   Is Orthogonal Slope Test Family
-- statement:
--   Definitions and structural lemmas for Is Orthogonal Slope Test Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/IsOrthogonalSlopeTestFamily.lean

import Mathlib
import Definitions.hex_aa.hex_3c.Def_Development_AutomorphicSpectrum_ParallelStatements_FiniteSums_BesselPeriodFreeData
import Definitions.hex_14.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicFormsHyp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi
  Formalism.IndefR.Mult MeasureTheory Matrix GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.SepInhab
def IsOrthogonalSlopeTestFamily (D : D7) (u : D.what₂.Word) (j : ℕ) (A : SlopeTestRemainingChoices (D.sp.Y j)) : Prop :=
  IsAuxiliaryHeckeCharacter (D.sp.Y j) j (D.mem u).A.T A ∧
    ∀ l, (∀ i < rho D j, hF (D.sp.Y j) (fun r => frameMat (D.sp.Y j) (D.sp.X j) (D.sp.iXY j) r l) (A.e i) = 0 ∧
        hF (D.sp.Y j) (fun r => frameMat (D.sp.Y j) (D.sp.X j) (D.sp.iXY j) r l) (A.ev i) = 0) ∧
      (HasZ D j → hF (D.sp.Y j) (fun r => frameMat (D.sp.Y j) (D.sp.X j) (D.sp.iXY j) r l) A.z = 0)
end GlobalTheory.CompanionTheory.SepInhab
end


