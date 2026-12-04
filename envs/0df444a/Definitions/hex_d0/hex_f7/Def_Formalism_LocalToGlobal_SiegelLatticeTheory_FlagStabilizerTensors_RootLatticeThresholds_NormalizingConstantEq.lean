-- Prove2me | Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:40:33.595597+00:00
-- url     : https://prove2.me/theorems/d0f72d18-ca84-5b2a-bf94-9f43112416ad
-- title:
--   Normalizing Constant Eq
-- statement:
--   Definitions and structural lemmas for Normalizing Constant Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Theorems.hex_be.hex_21.Thm_Formalism_L2_SG_PackageTie2_tr_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section HS
variable {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
variable {Wq' Wp' : Type} [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
  [NormedAddCommGroup Wp'] [InnerProductSpace ℂ Wp'] [CompleteSpace Wp']
end HS
section Iso
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} [Fintype Tau] {hc : Word → Tau → HCParam R}
end Iso
section Tr
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {hK : X.LevelSubgroupCharacter}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)} {cs : ColSys X u what₂} {cs' : ColSys X u' rows'}
  {hinj : Function.Injective (sharp hK cs)} {hinj' : Function.Injective (sharp hK cs')}
def shTAdd (hinj : Function.Injective (sharp hK cs)) : ColT hinj →+ CM cs where
  toFun := shT hinj
  map_zero' := shT_zero hinj
  map_add' := shT_add hinj
variable (hb : Function.Bijective (shT hinj)) (hb' : Function.Bijective (shT hinj'))
def trAdd : (CM cs' →L[ℂ] CM cs) →+ (ColT hinj' →L[ℂ] ColT hinj) where
  toFun := tr hb hb'
  map_zero' := by
    ext1 T'
    rw [tr_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply]
    apply shT_injective hinj
    rw [shT_shInv, shT_zero]
  map_add' A B := by
    ext1 T'
    rw [ContinuousLinearMap.add_apply, tr_apply, tr_apply, tr_apply, ContinuousLinearMap.add_apply, shInv_add]
end Tr
section Ties
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)
end Ties
section Dim
variable {D : D7} (X : HidaSetting D)
end Dim
section FinX
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} (Y : Full X)
end FinX
end Formalism.L2.SG.Pf


