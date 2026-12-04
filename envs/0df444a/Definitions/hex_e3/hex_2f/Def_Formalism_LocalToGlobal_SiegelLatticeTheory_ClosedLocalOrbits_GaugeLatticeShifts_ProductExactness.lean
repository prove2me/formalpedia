-- Prove2me | Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:27:32.541935+00:00
-- url     : https://prove2.me/theorems/e32fe5f1-18c5-578f-b6a6-48161acc6e73
-- title:
--   Product Exactness
-- statement:
--   Definitions and structural lemmas for Product Exactness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ProductExactness.lean

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_dc.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObjInhab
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
open scoped ComplexConjugate
open Matrix
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
def WittGram : Prop :=
  ∀ (n m : ℕ) (ε : Fin n → Bool) (x y : Fin m → Fin n → ℂ),
    (∀ i j, hJ ε (x i) (x j) = hJ ε (y i) (y j)) →
    (Matrix.of fun i j => hJ ε (x i) (x j)).det ≠ 0 → ∃ g : Formalism.REAL.UJ ε, ∀ i, uMat g *ᵥ x i = y i
section Pure
variable {n : ℕ} (ε : Fin n → Bool)
def tup {r : ℕ} (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) : (Fin r ⊕ Fin r) ⊕ Unit → Fin n → ℂ
  | .inl (.inl a) => e a
  | .inl (.inr a) => f a
  | .inr _ => z
end Pure
section Glob
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Glob
end Formalism.L2.SG.RealObj.InfCut.ProductExactness


