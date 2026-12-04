-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.Unip.mL_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:55:25.888161+00:00
-- url     : https://prove2.me/submissions/dd9acd17-7e46-438a-87b4-31e6cf54b20e

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_90.hex_ce.Thm_Formalism_L2_SG_Pf_BunEx_Unip_smul_Lf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
open Formalism.L2.SG.Pf.BunEx.Unip
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.BunEx.Unip
theorem _root_.solution {g₀ : ℕ} (hdiv : g₀ ∣ g) : ∀ v ∈ mL I g, ∃ z ∈ I.Lf, v = (g₀ : I.E ⊗[I.F] Af I.F) • z := by
  obtain ⟨q, rfl⟩ := hdiv
  let N : Submodule (IntAf I.F I.E) (VA I) :=
    { carrier := {v | ∃ z ∈ I.Lf, v = (g₀ : I.E ⊗[I.F] Af I.F) • z}
      add_mem' := fun {a b} ⟨z, hz, ha⟩ ⟨z', hz', hb⟩ => ⟨z + z', add_mem hz hz', by rw [ha, hb, smul_add]⟩
      zero_mem' := ⟨0, zero_mem _, by rw [smul_zero]⟩
      smul_mem' := fun c a ⟨z, hz, ha⟩ => ⟨(c : I.E ⊗[I.F] Af I.F) • z, smul_Lf I c.2 hz, by
        show (c : I.E ⊗[I.F] Af I.F) • a = _
        rw [ha, smul_comm]⟩ }
  have hle : mL I (g₀ * q) ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(q : I.E ⊗[I.F] Af I.F) • y, smul_Lf I (natCast_mem _ q) hy, ?_⟩
    rw [← mul_smul, Nat.cast_mul]
  exact fun v hv => hle hv
end Formalism.L2.SG.Pf.BunEx.Unip
