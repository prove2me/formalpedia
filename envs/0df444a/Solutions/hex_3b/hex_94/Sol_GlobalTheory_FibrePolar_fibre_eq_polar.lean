-- Prove2me | solution 1 for GlobalTheory.FibrePolar.fibre_eq_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:59:22.063253+00:00
-- url     : https://prove2.me/submissions/6953e039-6462-4400-ae63-ddd677cd4df4

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
import Theorems.hex_c4.hex_0a.Thm_GlobalTheory_FibrePolar_restrict_eq
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_FibrePolar_continuous_qf
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_df.hex_29.Thm_GlobalTheory_FibrePolar_continuous_pt
import Theorems.hex_2e.hex_d5.Thm_GlobalTheory_FibrePolar_pt_sg
import Theorems.hex_77.hex_ad.Thm_GlobalTheory_FibrePolar_isFibreFamily_fam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibrePolar
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.FibrePolar
theorem _root_.solution : ∀ (P Q P' Q' : ℕ) (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)),
    SignCompat e → ∀ fib : ℝ → Measure (Sp P Q), IsDxDq fib → ∀ S : Set (Sp P Q),
      MeasurableSet S → (∀ y ∈ S, y (e none) ≠ 0) →
      fib (sg (e none)) S = (2 : ℝ≥0∞) ^ (P' + Q') * (volume : Measure (ℝ × Sp P' Q'))
        {t | t.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧ polarPt e t ∈ S} := by
  intro P Q P' Q' e he fib hfib S hS hS0
  have hO : IsOpen {y : Sp P Q | y (e none) ≠ 0} :=
    isOpen_ne_fun (continuous_apply _) continuous_const
  have key := restrict_eq (dx P Q) qf {y | y (e none) ≠ 0} {x | x ≠ 0} _ fib (fam e) (sg (e none))
    continuous_qf.measurable hO (fun y hy h0 => hy (congrFun h0 _)) subset_rfl hfib
    (isFibreFamily_fam he)
  have hsub : S ⊆ {y | y (e none) ≠ 0} := hS0
  have hm : Measurable fun p => pt e (sg (e none), p) :=
    ((continuous_pt e).comp (by fun_prop)).measurable
  rw [← Measure.restrict_eq_self _ hsub, key, Measure.restrict_eq_self _ hsub, fam,
    Measure.smul_apply, Measure.restrict_eq_self _ hsub, Measure.map_apply hm hS, smul_eq_mul,
    base, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply (hm hS),
    ← Measure.volume_eq_prod]
  congr 2
  ext p
  simp [pt_sg, and_comm]
end GlobalTheory.FibrePolar
