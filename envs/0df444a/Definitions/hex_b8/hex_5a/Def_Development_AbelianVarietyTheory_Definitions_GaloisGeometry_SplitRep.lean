-- Prove2me | Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:35.412609+00:00
-- url     : https://prove2.me/theorems/b85a20f2-41ce-56b3-9c4a-ed45d626ab33
-- title:
--   Split Rep
-- statement:
--   Definitions and structural lemmas for Split Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SplitRep.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitCoef
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual
def SplitRep {k Γ : Type} [Field k] [Group Γ] {a : ℕ} (ρ : Γ →* GL (Fin a) k) : Prop :=
  ∀ W, IsIrrSub ρ W → AbsIrrSub ρ W
def OSplitAt (D : D7) (i : D.nd.Loc) : Prop :=
  ∀ (x : D.nd.X i) (r : GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)), IsHeckeGalois D.nd i x r →
    SplitRep (mapRep (algebraMap (D.nd.O i) (Kf D.nd i)) r)
def OSplit (D : D7) : Prop := ∀ i, OSplitAt D i
end GlobalTheory.SplitCoef
end


