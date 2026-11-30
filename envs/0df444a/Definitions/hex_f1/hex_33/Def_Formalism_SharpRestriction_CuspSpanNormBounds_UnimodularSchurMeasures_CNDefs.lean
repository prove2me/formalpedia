-- Prove2me | Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:12:46.809058+00:00
-- url     : https://prove2.me/theorems/f133beba-0d2f-4f43-8b76-68277ad5dfe2
-- title:
--   CNDefs
-- statement:
--   Definitions and structural lemmas for CNDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CNDefs.lean

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_75.hex_22.Def_Formalism_FlagUnipotentLattices_FlagUnipotentLatticeOfRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
structure CSize (X : CData) where
  tau1 : X.I.GA → ℝ
  I0 : Set X.I.GA
  str : ∀ J : ℕ, Composition J → Set X.I.GA
  tau : ∀ (J : ℕ) (c : Composition J), X.I.GA → Fin c.length → ℝ
  kap : ∀ J : ℕ, Composition J → ℝ
def cn_Y (X : CData) : ℝ := Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b
def cn_tauS (X : CData) (C₁ : ℝ) : ℝ := cn_Y X ^ (-(C₁ * (X.qq : ℝ)))
def CSize.Mod {X : CData} (S : CSize X) (C₁ : ℝ) : Set X.I.GA := {x | cn_tauS X C₁ ≤ S.tau1 x}
def CSize.Strata {X : CData} (S : CSize X) : Prop :=
  Measurable S.tau1 ∧ (∀ J c, MeasurableSet (S.str J c)) ∧ (∀ J c, Measurable (S.tau J c)) ∧
    (∀ x, x ∈ S.I0 ∨ ∃ J, 1 ≤ J ∧ J ≤ X.qq ∧ ∃ c, x ∈ S.str J c) ∧ (∀ x ∈ S.I0, S.tau1 x = 1 / 2) ∧
    (∀ x, 0 < S.tau1 x ∧ S.tau1 x ≤ 1 / 2) ∧
    ∀ J c, ∀ x ∈ S.str J c, ∀ a, S.tau1 x ≤ S.tau J c x a
end Formalism.MainNotions.LeviCoordinates
end


