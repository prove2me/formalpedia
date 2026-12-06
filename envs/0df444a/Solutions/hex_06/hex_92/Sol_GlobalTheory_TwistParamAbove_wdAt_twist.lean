-- Prove2me | solution 1 for GlobalTheory.TwistParamAbove.wdAt_twist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:42:02.130388+00:00
-- url     : https://prove2.me/submissions/0d173b4c-3751-41a6-9cc2-d8f6da8cffaf

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_79.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFrobSSWdRep
import Definitions.hex_8b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PotSemistableParameterCoefficientFieldEnlargeStatement
import Definitions.hex_43.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstLetterTwistTensorEquivStatement
import Definitions.hex_2d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TensorFrobeniusSemisimplificationStatement
import Definitions.hex_e8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterTwistPotentiallySemistable
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_Pst_IsModel_enlarge
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_Pst_wdAt_of_isPstAt
import Theorems.hex_60.hex_19.Thm_GlobalTheory_PstExt_isPst_enlarge
import Theorems.hex_d2.hex_59.Thm_GlobalTheory_T_potSemistableParameter_coefficientField_enlarge
import Theorems.hex_60.hex_58.Thm_GlobalTheory_TwistParamAbove_isModel_twist
import Theorems.hex_3b.hex_74.Thm_GlobalTheory_TwistParamAbove_wdPst_twist_one_field
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.WeilDeligne
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwistParamAbove
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (ι : Loc.Om l ≃+* ℂ) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver (F := E) A w) (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : GlobalTheory.Pst.Induces Bw) (a : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin a) (Loc.Om l)) (c : ↥(Dec (F := E) A) →* GL (Fin 1) (Loc.Om l)), Continuous (fun g => ((r g : GL (Fin a) (Loc.Om l)) : Matrix (Fin a) (Fin a) (Loc.Om l))) → Continuous (fun g => ((c g : GL (Fin 1) (Loc.Om l)) : Matrix (Fin 1) (Fin 1) (Loc.Om l))) → GlobalTheory.Pst.IsPstAt P Bw r → GlobalTheory.Pst.IsPstAt P Bw c → GlobalTheory.Pst.IsPstAt P Bw (Formalism.MainNotions.SumRepresentations.At.twGL r (Matrix.GeneralLinearGroup.det.comp c)) → GlobalTheory.Pst.wdAt P ι Bw h hj (Formalism.MainNotions.SumRepresentations.At.twGL r (Matrix.GeneralLinearGroup.det.comp c)) = (GlobalTheory.Pst.wdAt P ι Bw h hj r).lpChar (GlobalTheory.Pst.wdAt P ι Bw h hj c) := by
  intro l _ P AI hT ι E Ω _ _ _ _ _ A w h O _ _ _ Bw hj a r c _ _ hr hc ht
  obtain ⟨L₁, r₁, hm₁, hp₁, e₁⟩ := wdAt_of_isPstAt ι Bw h hj hr
  obtain ⟨L₂, c₂, hm₂, hp₂, e₂⟩ := wdAt_of_isPstAt ι Bw h hj hc
  obtain ⟨L₃, t₃, hm₃, hp₃, e₃⟩ := wdAt_of_isPstAt ι Bw h hj ht
  have l₁ : L₁.1 ≤ (supExt (supExt L₁ L₂) L₃).1 := le_sup_left.trans le_sup_left
  have l₂ : L₂.1 ≤ (supExt (supExt L₁ L₂) L₃).1 := le_sup_right.trans le_sup_left
  have l₃ : L₃.1 ≤ (supExt (supExt L₁ L₂) L₃).1 := le_sup_right
  have hmt := isModel_twist (hm₁.enlarge l₁) (hm₂.enlarge l₂)
  have hu := IsModel.unique Bw (r := Formalism.MainNotions.SumRepresentations.At.twGL r (Matrix.GeneralLinearGroup.det.comp c)) (hm₃.enlarge l₃) hmt
  have q₃ := GlobalTheory.PstExt.isPst_enlarge P Bw l₃ t₃ hp₃
  rw [hu] at q₃
  rw [e₁, e₂, e₃, ← GlobalTheory.T.potSemistableParameter_coefficientField_enlarge P ι Bw h hj l₃ t₃ hp₃, hu, ← GlobalTheory.T.potSemistableParameter_coefficientField_enlarge P ι Bw h hj l₁ r₁ hp₁, ← GlobalTheory.T.potSemistableParameter_coefficientField_enlarge P ι Bw h hj l₂ c₂ hp₂]
  exact wdPst_twist_one_field P AI hT ι Bw h hj _ _ (GlobalTheory.PstExt.isPst_enlarge P Bw l₁ r₁ hp₁)
    (GlobalTheory.PstExt.isPst_enlarge P Bw l₂ c₂ hp₂) q₃
