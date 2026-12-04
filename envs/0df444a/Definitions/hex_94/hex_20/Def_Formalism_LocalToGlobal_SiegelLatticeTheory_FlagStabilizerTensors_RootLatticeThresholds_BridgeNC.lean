-- Prove2me | Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:13:31.609128+00:00
-- url     : https://prove2.me/theorems/942078ac-e6d1-56b8-969e-de6c930f8d09
-- title:
--   Bridge NC
-- statement:
--   Definitions and structural lemmas for Bridge NC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeNC.lean

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
namespace Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
section Pt
variable {K : Type} [Field K] (σ : K →+* ℂ) (κ : ℂ) (r : ℕ)
def Af (x : ℕ) : ℂ := star (κ ^ (r - x))
def Bf (y : ℕ) : ℂ := (-1) ^ (r - y) * κ ^ (r - y)
def blkF (x y : ℕ) : ℂ := (-1) ^ ((r - x) + (r - y)) * κ ^ ((r - x) + (r - y))
def lptOf : ℕ → List (K × ℕ) → Formalism.FourierDecayAlt.C.LPt
  | _, [] => []
  | o, (t, s) :: rest => (s, blkF κ r o (o + s - 1) * σ t) :: lptOf (o + s) rest
end Pt
section Model
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end Model
section PointMat
variable {K : Type} [Field K] (σ : K →+* ℂ) (κ : ℂ) (r : ℕ)
end PointMat
section NX
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
def IsXv (v : Fin (2 * r + k + 1) → ℂ) : Prop := ∀ i : Fin (2 * r + k + 1), r ≤ i.val → v i = 0
def NoXs (v : Fin (2 * r + k + 1) → ℂ) : Prop := ∀ a : Fin r, v (Formalism.QuantumDeterminants.esI k r a) = 0
end NX
section NX2
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
structure NLike (F : PtRepPf.Fr ε r k) (g : Matrix (Fin n) (Fin n) ℂ) : Prop where
  he : ∀ a, g *ᵥ F.e a = F.e a
  hz : g *ᵥ F.z = F.z
  hy : ∀ y, (∀ a, hJ ε (F.e a) y = 0) → (g - 1) *ᵥ y ∈ Submodule.span ℂ (Set.range F.e)
end NX2
section PlaceNC
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
end PlaceNC
end Formalism.L2.SG.Pf.Bridge


