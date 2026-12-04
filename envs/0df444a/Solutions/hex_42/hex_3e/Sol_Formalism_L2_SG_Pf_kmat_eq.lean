-- Prove2me | solution 1 for Formalism.L2.SG.Pf.kmat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:10:48.525291+00:00
-- url     : https://prove2.me/submissions/b8553768-f2fc-484c-9efd-21f4d17e0882

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Theorems.hex_ac.hex_5f.Thm_Formalism_L2_SG_Pf_weightConst_nonneg
import Theorems.hex_7f.hex_0e.Thm_Formalism_L2_SG_Pf_normalizing_constant_eq_of_dimTie
import Theorems.hex_bb.hex_fa.Thm_Formalism_L2_SG_PackageTie2_inner_colT
import Theorems.hex_a4.hex_90.Thm_Formalism_L2_SG_PackageTie2_shT_tr
import Theorems.hex_ef.hex_6c.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_weightConst_nonneg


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)
namespace Formalism.L2.SG.Pf
theorem _root_.solution {u u' : D.what₂.Word} (hd : DimTie (X := X) u) (hd' : DimTie (X := X) u')
    (K : CM (Y.cs u') →L[ℂ] CM (Y.cs u))
    (hK : ∀ (T : Cu X u Y.hK) (T' : Cu X u' Y.hK),
      Kform X u u' Y.hK (Y.Dt u) (Y.Dt u') (Y.FN u) (Y.FN u') T T' =
        ⟪K (sharp Y.hK (Y.cs u') T'), sharp Y.hK (Y.cs u) T⟫_ℂ) :
    Kmat (sOf hF) u u' = tr (hF.shBij u) (hF.shBij u') K := by
  have := finiteDimensional_colT (hF.shBij u)
  have := finiteDimensional_colT (hF.shBij u')
  have := FiniteDimensional.complete ℂ (ColT (hF.shInj u))
  have := FiniteDimensional.complete ℂ (ColT (hF.shInj u'))
  have : FiniteDimensional ℂ (HHX X) := hF.finHH
  have := FiniteDimensional.complete ℂ (HHX X)
  have aux : ∀ (T : ColT (hF.shInj u)) (T' : ColT (hF.shInj u')),
      ⟪T, (Kmat (sOf hF) u u' T' : ColT (hF.shInj u))⟫_ℂ = ⟪T, tr (hF.shBij u) (hF.shBij u') K T'⟫_ℂ := by
    intro T T'
    rw [inner_colT _ T (tr _ _ K T'), shT_tr]
    refine Eq.trans ?_ (hK T T')
    have hc : (Formalism.MainNotions.S.c0 (sOf hF) u * Formalism.MainNotions.S.c0 (sOf hF) u') ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (c0X X u (Y.FN u) * c0X X u' (Y.FN u')))⁻¹ := by
      rw [normalizing_constant_eq_of_dimTie hF hd, normalizing_constant_eq_of_dimTie hF hd', Real.sqrt_eq_rpow,
        ← Real.rpow_neg (mul_nonneg (weightConst_nonneg hF u) (weightConst_nonneg hF u'))]
    change ⟪T, (((Formalism.MainNotions.S.c0 (sOf hF) u * Formalism.MainNotions.S.c0 (sOf hF) u') ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        (ContinuousLinearMap.adjoint (puC hF u)) (puC hF u' T')⟫_ℂ = _
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hc]
    rfl
  exact ContinuousLinearMap.ext fun T' => ext_inner_left ℂ fun T => aux T T'
end Formalism.L2.SG.Pf
