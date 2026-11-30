-- Prove2me | Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:04:23.764638+00:00
-- url     : https://prove2.me/theorems/5b89eee1-b980-5ec8-8321-74f57a857a63
-- title:
--   Exterior Wedge Sq Zero
-- statement:
--   Definitions and structural lemmas for Exterior Wedge Sq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ExteriorWedgeSqZero.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section LamSec
variable {k : ℕ} {A : Type*} [CommRing A]
def Wop (x : Fin k → A) : Module.End A (Finset (Fin k) → A) := ∑ a, x a • exteriorWedge A a
def Iop (y : Fin k → A) : Module.End A (Finset (Fin k) → A) := ∑ a, y a • exteriorContraction A a
def img (m : Matrix (Fin k) (Fin k) A) (I : Finset (Fin k)) : Finset (Fin k) → A :=
  if h : I.Nonempty then wedgeR (m (I.max' h)) (img m (I.erase (I.max' h))) else extOne
termination_by I.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem _ _)
def LamL (m : Matrix (Fin k) (Fin k) A) : Module.End A (Finset (Fin k) → A) :=
  ∑ I, (LinearMap.proj I : (Finset (Fin k) → A) →ₗ[A] A).smulRight (img m I)
def abelian₂ (m : Matrix (Fin k) (Fin k) A) : Matrix (Finset (Fin k)) (Finset (Fin k)) A := fun I J => img m I J
end LamSec
end Formalism.MainNotions.LemmaBAlt


