-- Prove2me | Definitions.hex_0f.hex_a9.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_GreenCuspLabels_GreenCuspidal
-- name    : Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_GreenCuspLabels_GreenCuspidal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:55:55.139135+00:00
-- url     : https://prove2.me/theorems/0fa9e8d9-2443-5c8b-ac20-a15f7321e0c1
-- title:
--   Green Cuspidal
-- statement:
--   Definitions and structural lemmas for Green Cuspidal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FiniteTypeHarishChandra/GreenCuspLabels/GreenCuspidal.lean

import Definitions.hex_47.hex_8b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_LabelMapNonempty
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal rootsBar
open ReciprocityTheory.Ty.Fin GlobalTheory.GLq GlobalTheory.CompanionTheory.TyFin.CuspIff GlobalTheory.CompanionTheory.TyFin.CuspLabel
noncomputable section
namespace PositivityTheory.GreenCharacters
variable {g : ℕ} [Fact g.Prime]
def conv (L : LabelDatum g) : LabelConv (ZMod g) where
  ι := L.teich
  ι_inj := L.teich_inj
  gen := L.gen
  gen_order d hd := by rw [ZMod.card]; exact L.gen_order d hd
  gen_norm d e hd he := by rw [ZMod.card]; exact L.gen_norm d e hd he
end PositivityTheory.GreenCharacters


