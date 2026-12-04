-- Prove2me | Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:37:55.615618+00:00
-- url     : https://prove2.me/theorems/2a2d4f71-7bfa-5e2c-bef3-630a0f82ac85
-- title:
--   Card Lattice Quot Prime
-- statement:
--   Definitions and structural lemmas for Card Lattice Quot Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Theorems.hex_59.hex_d0.Thm_GlobalTheory_AdelicLattice_incl_mem_lamAf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
namespace GlobalTheory.AdelicLattice
def inclLat (I : AutInst) : I.L →+ I.Lf where
  toFun x := ⟨fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x.1 i), incl_mem_lamAf I.L x.2⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun i => map_add _ (x.1 i) (y.1 i))
end GlobalTheory.AdelicLattice


