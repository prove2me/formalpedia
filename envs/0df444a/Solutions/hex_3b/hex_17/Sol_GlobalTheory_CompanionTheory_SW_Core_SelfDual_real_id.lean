-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.SelfDual.real_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:00:34.279337+00:00
-- url     : https://prove2.me/submissions/bf6e7e87-30fe-4d4f-981a-9897facd84fc

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable {F : Type} [Field F] [NumberField F] {ι : Type}
variable [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace (A F)] [BorelSpace (A F)]
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
theorem _root_.solution (k s d : ℝ) (n : ℕ) (hk : k ≠ 0) (hs : s ≠ 0) (hd : d ≠ 0) :
    k ^ n * s⁻¹ * d⁻¹ * (k ^ n * s⁻¹ * (d * (s * s) * ((k * k)⁻¹) ^ n)) = 1 := by
  have h : ((k * k)⁻¹) ^ n = (k ^ n)⁻¹ * (k ^ n)⁻¹ := by rw [inv_pow, mul_pow, mul_inv]
  have hkn := pow_ne_zero n hk
  rw [h]
  field_simp
end GlobalTheory.CompanionTheory.SW.Core.SelfDual
