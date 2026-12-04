-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunA.chi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:37:26.958987+00:00
-- url     : https://prove2.me/submissions/e2421047-c701-4026-8acd-74a900541b22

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
import Theorems.hex_64.hex_73.Thm_Formalism_L2_SG_Pf_BunA_unit_mul_star
import Theorems.hex_dc.hex_88.Thm_Formalism_L2_SG_Pf_BunA_level_subgroup_inv_mem
import Theorems.hex_5d.hex_b9.Thm_Formalism_L2_SG_Pf_BunA_chi_mul
import Theorems.hex_43.hex_4a.Thm_Formalism_L2_SG_Pf_BunA_chi_norm
import Theorems.hex_1a.hex_8f.Thm_Formalism_L2_SG_Pf_BunA_chi_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
open scoped ComplexOrder TensorProduct Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunA
variable (I : AutInst) (g : ℕ) {ψ : I.E ⊗[I.F] Af I.F → ℂ} {r k : ℕ}
  (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
variable {I g e0 f0 z0 bw bwd}
variable (h : FrameOK I g e0 f0 z0 bw bwd ψ)
include h
namespace Formalism.L2.SG.Pf.BunA
theorem _root_.solution {x : I.Gf} (hx : x ∈ K2set I g e0 z0 bw) :
    chi2f I ψ g e0 f0 z0 bw bwd x⁻¹ = star (chi2f I ψ g e0 f0 z0 bw bwd x) := by
  have h1 := chi_mul h (level_subgroup_inv_mem h hx) hx
  rw [inv_mul_cancel, chi_one h] at h1
  have h2 := unit_mul_star (chi_norm h hx)
  calc chi2f I ψ g e0 f0 z0 bw bwd x⁻¹
      = chi2f I ψ g e0 f0 z0 bw bwd x⁻¹ * (chi2f I ψ g e0 f0 z0 bw bwd x *
          star (chi2f I ψ g e0 f0 z0 bw bwd x)) := by rw [h2, mul_one]
    _ = star (chi2f I ψ g e0 f0 z0 bw bwd x) := by rw [← mul_assoc, ← h1, one_mul]
end Formalism.L2.SG.Pf.BunA
