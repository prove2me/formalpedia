-- Prove2me | Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFamilySurjectiveIffGeometricPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFamilySurjectiveIffGeometricPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:29:01.649648+00:00
-- url     : https://prove2.me/theorems/9d7fdc13-b719-50f2-aacf-20c97806caed
-- title:
--   Torsion Family Surjective Iff Geometric Point
-- statement:
--   Definitions and structural lemmas for Torsion Family Surjective Iff Geometric Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFamilySurjectiveIffGeometricPoint.lean

import Mathlib
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.HTSympCover
namespace GlobalTheory.TorsCount
variable {κ Q : Type} [Fintype κ] [Group Q]
def red (M : ℕ) (e : (κ → ℤ) → Q) (hpow : ∀ a, e a ^ M = 1) : (κ → ZMod M) → {g : Q // g ^ M = 1} :=
  fun c => ⟨e fun i => ((c i).val : ℤ), hpow _⟩
end GlobalTheory.TorsCount
namespace GlobalTheory.HTSympCover
end GlobalTheory.HTSympCover


