-- Prove2me | Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:13:55.873383+00:00
-- url     : https://prove2.me/theorems/2eda1a92-247d-5f1f-85dd-5e30896fd708
-- title:
--   Root Coordinate Frames
-- statement:
--   Definitions and structural lemmas for Root Coordinate Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RootCoordinateFrames.lean

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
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
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
namespace Formalism.L2.SG.RealObj.RootCoordinateFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def NRealize : Prop :=
  ∀ (n r : ℕ) (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ),
    (∀ a b, hJ ε (e a) (e b) = 0) → (∀ a b, hJ ε (f a) (f b) = 0) →
    (∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0) →
    (∀ a, hJ ε (e a) z = 0 ∧ hJ ε (f a) z = 0) → hJ ε z z ≠ 0 →
    ∀ P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, IsLoUni P →
      ∃ s : Formalism.REAL.UJ ε, InN ε e z (uMat s) ∧ ∀ a, uMat s *ᵥ fam e z a = ∑ c, P a c • fam e z c
def RootCoordFrame : Prop :=
  ∀ (n r : ℕ) (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ),
    (∀ a b, hJ ε (f a) (e b) = if a = b then 1 else 0) → (∀ a, hJ ε (f a) z = 0) →
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
      (∀ a, g *ᵥ fam e z a = ∑ c, P a c • fam e z c) →
      ∀ a : Fin r, rootCoord ε e f z g a = P a.succ a.castSucc
def TraceSum : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (g : ℕ) (x : X.B.I.E),
    ∏ v, Complex.exp (2 * Real.pi * Complex.I * ((X.B.I.φ v x + star (X.B.I.φ v x)) / (g : ℂ))) =
      Formalism.L2.SG.PairVal.psiInf g (X.ιE x)
def ZhatNAct : Prop :=
  ∀ (n r : ℕ) (ε : Fin n → Bool) (f f' : Fin (r + 1) → Fin n → ℂ) (s si s' g : Matrix (Fin n) (Fin n) ℂ)
    (P P' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
    si * s = 1 → (∀ x y, hJ ε (s *ᵥ x) (s *ᵥ y) = hJ ε x y) →
    (∀ a, s *ᵥ f a = ∑ c, P a c • f c) → (∀ b, s' *ᵥ f' b = ∑ c, P' b c • f' c) →
    Zhat ε f f' (si * g * s') = P.map star * Zhat ε f f' g * P'.transpose
def FrameAtV : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F),
    (∀ a b, hJ (X.B.I.ε v) (rv X.B.I v (X.eR a)) (rv X.B.I v (X.eR b)) = 0) ∧
    (∀ a b, hJ (X.B.I.ε v) (rv X.B.I v (X.fR a)) (rv X.B.I v (X.fR b)) = 0) ∧
    (∀ a b, hJ (X.B.I.ε v) (rv X.B.I v (X.eR a)) (rv X.B.I v (X.fR b)) = if a = b then 1 else 0) ∧
    (∀ a b, hJ (X.B.I.ε v) (rv X.B.I v (X.fR a)) (rv X.B.I v (X.eR b)) = if a = b then 1 else 0) ∧
    (∀ a, hJ (X.B.I.ε v) (rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)) = 0 ∧
      hJ (X.B.I.ε v) (rv X.B.I v (X.fR a)) (rv X.B.I v (X.zR u)) = 0) ∧
    hJ (X.B.I.ε v) (rv X.B.I v (X.zR u)) (rv X.B.I v (X.zR u)) = -(Tw u : ℂ) ∧ Tw u ≠ 0
end Formalism.L2.SG.RealObj.RootCoordinateFrames


