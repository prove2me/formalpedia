-- Prove2me | Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:56.001867+00:00
-- url     : https://prove2.me/theorems/c551a3c3-04fe-5b4e-be67-b41e15ba8ca5
-- title:
--   Endomorphism Index Bound
-- statement:
--   Definitions and structural lemmas for Endomorphism Index Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EndomorphismIndexBound.lean

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_39.hex_4d.Def_Formalism_CharacterColumnKernels_Assemble
import Definitions.hex_e3.hex_b4.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CongMem
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_a6.hex_23.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IsUnitDetOfConst
import Definitions.hex_5f.hex_87.Def_Formalism_CharacterColumnKernels_StatLowestInZ
import Definitions.hex_10.hex_ba.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelLengthBound
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_c4.hex_21.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SumIteLe
import Definitions.hex_5e.hex_ea.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SplitFibre
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_04.hex_30.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_IdemNormalForm
import Mathlib
import Definitions.hex_15.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SmulEqZeroIffCrit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module IsDiscreteValuationRing Formalism.BasicNotions
namespace Formalism.MainNotions.TruncatedSeriesCountingIdentities
namespace Br
section Quot
variable {O : Type*} [CommRing O] {V : Type*} [AddCommGroup V] [Module O V]
end Quot
section Bump
variable {O : Type*} [CommRing O] [IsDomain O] {X : Type*} [Fintype X] [DecidableEq X]
  (T : Subalgebra O (X → O))
end Bump
section Main
open Formalism.NG Formalism.NG.QuotientPowerLengths
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type} [Fintype X]
  {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M)
def actK : T →ₐ[O] Module.End (FractionRing O) (TensorProduct O (FractionRing O) M) :=
  (Module.End.baseChangeHom O (FractionRing O) M).comp act
def latIn (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] :
    Submodule O (TensorProduct O (FractionRing O) M) :=
  LinearMap.range (TensorProduct.mk O (FractionRing O) M 1)
end Main
section Unit
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
end Unit
section Del
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Del
end Br
end Formalism.MainNotions.TruncatedSeriesCountingIdentities


