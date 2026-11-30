-- Prove2me | Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:28:15.534611+00:00
-- url     : https://prove2.me/theorems/bd5d1336-c593-4c35-a2f9-36baba9f0144
-- title:
--   PBGCongr
-- statement:
--   Definitions and structural lemmas for PBGCongr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section pres
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def PresGV (T : (B.Mat k ρ → V) → (B.Mat k ρ → V)) : Prop :=
  ∀ f f₂ : B.Mat k ρ → V, (∀ g ∈ B.GV k ρ, f g = f₂ g) → ∀ g ∈ B.GV k ρ, T f g = T f₂ g
def OpG (T : D.Op (B.Mat k ρ → V)) : Prop := PresGV (T : (B.Mat k ρ → V) → (B.Mat k ρ → V))
variable {S : Type} [Fintype S] [DecidableEq S]
def SlopeTestChoicesGrowth (M : Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V))) : Prop := ∀ a b, OpG (M a b)
def EntrywiseGood (M : Wd.M2 (Wd.SlopeTestRemainingChoices S (D.Op (B.Mat k ρ → V)))) : Prop := ∀ p q, SlopeTestChoicesGrowth (M p q)
end pres
section levels
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
end levels
end Formalism.FourierDecayAlt.P.PBG


