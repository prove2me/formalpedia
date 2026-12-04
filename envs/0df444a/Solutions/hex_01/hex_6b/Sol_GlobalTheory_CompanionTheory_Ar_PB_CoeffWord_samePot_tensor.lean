-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.samePot_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:22:51.801601+00:00
-- url     : https://prove2.me/submissions/8dbe9fdb-7b09-43e1-93d1-3f84495c3eb7

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
import Theorems.hex_cb.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_CoeffWord_holoOn_sub_set
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06
import Theorems.hex_f0.hex_f2.Thm_ReciprocityTheory_AnForm_M_holoOn_add
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
theorem _root_.solution {P J : Ideal (MRing ι)} {D : ℕ} (R : AnLogRes P J D) {Y : Type} [TopologicalSpace Y]
    {π : R.X → Y} (hπ : Continuous π) {A B : HermLine ι} {Q Q' W : LocPot Y}
    (hA : SamePot R.A Set.univ (potOf R A) (Q.pullback π hπ))
    (hB : SamePot R.A Set.univ (potOf R B) (Q'.pullback π hπ))
    (hW : ∀ x y, W.φ x y = Q.φ x y + Q'.φ x y) :
    SamePot R.A Set.univ (potOf R (A.tensor B)) (W.pullback π hπ) := by
  intro x _
  obtain ⟨V₁, o₁, m₁, G₁, h₁, e₁⟩ := hA x trivial
  obtain ⟨V₂, o₂, m₂, G₂, h₂, e₂⟩ := hB x trivial
  refine ⟨(V₁ ∩ V₂) ∩ R.U x, (o₁.inter o₂).inter (R.isOpen_U x), ⟨⟨m₁, m₂⟩, R.mem_U x⟩, fun z => G₁ z + G₂ z,
    holoOn_sub_set (holoOn_add R.A h₁ h₂) Set.inter_subset_left, ?_⟩
  rintro y ⟨⟨y1, y2⟩, y3⟩
  have hz := (R.mem x y y3).1
  have a1 := e₁ y y1
  have a2 := e₂ y y2
  simp only [potOf, LocPot.pullback, HermLine.tensor] at a1 a2 ⊢
  rw [Real.log_mul (A.pos _ hz).ne' (B.pos _ hz).ne', hW, Complex.add_re]
  linarith
end GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
