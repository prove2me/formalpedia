-- Prove2me | solution 1 for GlobalTheory.LatticeDensity.vol_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:05:17.422051+00:00
-- url     : https://prove2.me/submissions/f551e158-1c84-4640-a058-31f5ddaf5c60

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Definitions.hex_8c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualRealMulRealDualEqOne
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureRealValuedLeExp
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibreMassConstOfNormEqOne
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardSumBinaryFormNeZero
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqIdOfIsUnramifiedAt
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldIffNoResidualRoot
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Theorems.hex_b4.hex_9a.Thm_GlobalTheory_LatticeDensity_card_residue
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_LatticeDensity_box_compact_open
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3a.hex_40.Thm_GlobalTheory_HaarLatticeScale_measureReal_valued_le_exp
import Theorems.hex_5d.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_one_lt_resCard
import Theorems.hex_93.hex_96.Thm_GlobalTheory_selfDual_real_mul_real_dual_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {V : Type} [AddCommGroup V] [Module (Fv F v) V] [TopologicalSpace V]
  {ι : Type} [Fintype ι] (e : V ≃L[Fv F v] (ι → Fv F v))
namespace GlobalTheory.LatticeDensity
theorem _root_.solution [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    (χ : V → V → ℂ) (hμ : SelfDual μ χ) (h1 : ∀ x x' y, χ (x + x') y = χ x y * χ x' y)
    (h2 : ∀ y, χ y 0 = 1) (m : ℤ) (hd : ∀ y, y ∈ box v e m ↔ ∀ x ∈ box v e 0, χ x y = 1) :
    μ.real (box v e 0 : Set V) = (SelfDualUnramifiedPlaces.resCard F v ^ m) ^ (-((Fintype.card ι : ℝ) / 2)) := by
  haveI := hμ.1
  have a1 := GlobalTheory.selfDual_real_mul_real_dual_eq_one V μ χ hμ h1 h2 _ _ (box_compact_open v e 0).1 (box_compact_open v e 0).2
    (box_compact_open v e m).1 (box_compact_open v e m).2 hd
  have a2 : μ.real (box v e m : Set V) = _ * μ.real (box v e 0 : Set V) := GlobalTheory.HaarLatticeScale.measureReal_valued_le_exp F v V μ ι e m
  rw [a2, card_residue] at a1
  have hN : 0 < SelfDualUnramifiedPlaces.resCard F v ^ m := zpow_pos (zero_lt_one.trans (SelfDualUnramifiedPlaces.one_lt_resCard F v)) _
  refine (pow_left_inj₀ measureReal_nonneg (Real.rpow_nonneg hN.le _) two_ne_zero).1 ?_
  rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hN.le,
    show -((Fintype.card ι : ℝ) / 2) * (2 : ℕ) = -(Fintype.card ι : ℝ) by push_cast; ring,
    Real.rpow_neg hN.le, Real.rpow_natCast]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← a1]
  ring
end GlobalTheory.LatticeDensity
