-- Prove2me | Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- name    : Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:09:01.726666+00:00
-- url     : https://prove2.me/theorems/03d0b4d3-7845-508a-bf7d-6d02f2dfe757
-- title:
--   Family Statement Of Scaled Lemmas
-- statement:
--   Definitions and structural lemmas for Family Statement Of Scaled Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
section Norms
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
end Norms
section Lat
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
  {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [Fintype κ] [DecidableEq κ]
end Lat
section Level
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
end Level
section Reals
end Reals
section Zero
end Zero
section Main
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.finiteLevelGroupFintype
variable {D : D7} {X : BaseLevelRowSide D}
end Main
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
namespace Formalism.MainNotions.DIV.Proofs
open Formalism.MainNotions
end Formalism.MainNotions.DIV.Proofs


