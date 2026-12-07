-- Prove2me | solution 1 for GlobalTheory.T.lintegral_unitCube_translates_slabPeriodic_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:56:05.68541+00:00
-- url     : https://prove2.me/submissions/555dbf26-00b6-4acb-9ade-434b218a7bb3

import Mathlib
import Definitions.hex_87.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUnitCubeTranslatesSlabPeriodicLe
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
import Definitions.hex_b5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUnitCubeTranslatesSlabPeriodicLeStatement
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_ArchDecay_lintegral_cube_slab_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddLeftInvariant] {N : ℕ} (ι : (Fin N → ℝ) →+ G) (π : G →+ (Fin N → ℝ)), Continuous ι → Continuous π → (∀ t, π (ι t) = t) → ∀ (U : Set G), MeasurableSet {w | w - ι (π w) ∈ U} → (∀ A : Set (Fin N → ℝ), IsCompact A → μ (π ⁻¹' A ∩ {w | w - ι (π w) ∈ U}) ≠ ⊤) → ∀ (φ : G → ℝ≥0∞), Measurable φ → (∀ w, ∀ u ∈ U, φ (w + u) = φ w) → ∀ y : G, μ (π ⁻¹' cube N ∩ {w | w - ι (π w) ∈ U}) * ∫⁻ t in cube N, φ (y + ι t) ≤ ∫⁻ w, φ w ∂μ := by
  first | exact @GlobalTheory.ArchDecay.lintegral_cube_slab_le | exact GlobalTheory.ArchDecay.lintegral_cube_slab_le | (intros; apply GlobalTheory.ArchDecay.lintegral_cube_slab_le <;> assumption)
end _root_.GlobalTheory.T
