-- Prove2me | Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T20:48:38.536304+00:00
-- url     : https://prove2.me/theorems/cb25d5dd-1217-57cb-a868-19879765627a
-- title:
--   Io DVariable Last Eq Top End
-- statement:
--   Definitions and structural lemmas for Io DVariable Last Eq Top End, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDVariableLastEqTopEnd.lean

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Theorems.hex_3f.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgTop_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
section
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
def tgStdE (L : LvDat C0 CE1 CE2 mu X β) : TgPlace X → Bool → Fin (X.m + 1) → ℕ
  | ⟨j, some i⟩, true, c => (β j).rz i c + (if c = 0 then (X.seg C0 CE1 CE2 j).P X.p i *
      (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i -
        (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (β j).w i else (β j).o i)) else 0)
  | ⟨j, some i⟩, false, c => (β j).ry i c + (if c = 0 then (X.seg C0 CE1 CE2 j).P X.p i *
      (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (β j).sg i else 0) else 0)
  | ⟨j, none⟩, true, c => if c = 0 then segAPlus X.TT X.aT j - (β j).oPlus else 0
  | ⟨j, none⟩, false, c => Fin.cases 0 (L.γ j) c
def tgStdX (h2 : 2 ≤ numSeg X.TT) (L : LvDat C0 CE1 CE2 mu X β) : MonH X :=
  Finsupp.equivFunOnFinite.symm fun v => tgStdE L ((Equiv.ofBijective _ (tgTop_bij X h2)).symm v.1.1) v.1.2 v.2
variable (O : Type) [CommRing O] [IsDomain O]
end
end Formalism.MainNotions.ColumnSystems.Pf


