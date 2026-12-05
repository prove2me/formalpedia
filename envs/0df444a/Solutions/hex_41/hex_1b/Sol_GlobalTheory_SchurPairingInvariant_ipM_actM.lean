-- Prove2me | solution 1 for GlobalTheory.SchurPairingInvariant.ipM_actM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:20:31.497374+00:00
-- url     : https://prove2.me/submissions/e567db9e-50c5-4bdf-a259-70b4619ce685

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralMulRight
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurPairingInvariantUnderStandardGroup
import Theorems.hex_1a.hex_f1.Thm_Formalism_IndefR_principalLevelFrame_actM_apply
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_08.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_measurableMulHA
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_f5.hex_4d.Thm_GlobalTheory_AdelicPointsUnimod_isMulRightInvariant_of_isHaarMeasure
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_SchurPairingInvariant_ipM_congr_of_iff
import Theorems.hex_30.hex_9a.Thm_GlobalTheory_SchurPairingInvariant_left_inv_of_mem_Minf
import Theorems.hex_d8.hex_2d.Thm_GlobalTheory_fundamentalDomain_integral_mul_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SchurPairingInvariant
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (θ : InfFam D) (M : DSModel V S) (n : ℕ) (P : principalLevelFrame.RowPsi V n) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), SchurAll D → V.SigOK → IsInfFam θ → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → ∀ (h : Formalism.AUTREP.GAf D.host.E n), ∀ x ∈ principalLevelFrame.Minf θ P M, ∀ y ∈ principalLevelFrame.Minf θ P M, ipM M μ 𝓕 (principalLevelFrame.actM P M h x) (principalLevelFrame.actM P M h y) = ipM M μ 𝓕 x y := by
  intro D V S θ M n P μ 𝓕 _ _ _ hμ h𝓕 h x hx y hy
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig V.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.measurableMulHA D.sp.cm.sig V.gram
  have : Countable (GQ V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma D.sp.cm.sig V.gram
  have := GlobalTheory.AdelicPointsUnimod.isMulRightInvariant_of_isHaarMeasure D V μ hμ
  apply ipM_congr_of_iff
  intro c
  have key : ∀ v v' : M.Vec, _ := fun v v' =>
    GlobalTheory.fundamentalDomain_integral_mul_right μ (GQ V) 𝓕 (fun g => star (x v g) * y v' g) (P.ψ h) h𝓕
      (fun γ hγ g => by simp only [left_inv_of_mem_Minf hx v γ hγ g, left_inv_of_mem_Minf hy v' γ hγ g])
  unfold IsMultIP
  simp only [principalLevelFrame.actM_apply]
  constructor
  · intro H v v'
    obtain ⟨k1, k2⟩ := key v v'
    exact ⟨k1.2 (H v v').1, k2 ▸ (H v v').2⟩
  · intro H v v'
    obtain ⟨k1, k2⟩ := key v v'
    exact ⟨k1.1 (H v v').1, k2.trans (H v v').2⟩
