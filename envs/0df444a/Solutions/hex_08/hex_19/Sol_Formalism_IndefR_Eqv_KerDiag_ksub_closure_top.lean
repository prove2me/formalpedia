-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.ksub_closure_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:40.195959+00:00
-- url     : https://prove2.me/submissions/c3403148-5154-4065-bb0d-be0d301e6635

import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_45.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteGroupDataSeriesIdempotentsLabelSums
import Mathlib
import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Definitions.hex_27.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_DensLow
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_65.hex_f1.Thm_Formalism_IndefR_Eqv_KerDiag_ksub_rep
import Theorems.hex_0f.hex_cc.Thm_Formalism_IndefR_Eqv_KerDiag_one_uh
import Theorems.hex_a4.hex_05.Thm_Formalism_IndefR_SchurOrthogonalityAlt_exists_gt_of_UJ
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
private theorem portHelperd46e57996af4 (M : DSModel V S) (τ : D.what₂.Tau) : M.fr τ * (M.fr τ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit τ))
end Formalism.IndefR.SchurOrthogonalityAlt
end
end


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
namespace Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
private theorem portHelper8f883818cedd : M.rep τ 1 = 1 := by
  show M.σ τ (M.fr τ * 1 * (M.fr τ)⁻¹) = 1
  rw [Matrix.mul_one, Formalism.IndefR.SchurOrthogonalityAlt.portHelperd46e57996af4]
  exact (M.ds τ).2.2.1.1.1
end Formalism.IndefR.Eqv.KerDiag
end
end


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
private theorem portHelper97d8f58c38b6 {τ : D.what₂.Tau} (g : Gt V τ) : gm g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := g.2
end Formalism.IndefR.SchurOrthogonalityAlt
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)

theorem solution (hlow : ∃ w0 : lowT M τ, ((w0 : M.sm τ) : M.H τ) ≠ 0) :
    (Ksub M τ).topologicalClosure = ⊤ := by
  obtain ⟨w0, hw0⟩ := hlow
  rcases (M.ds τ).2.2.2.1 (Ksub M τ).topologicalClosure (Submodule.isClosed_topologicalClosure _) (by
      intro h hh v hv
      obtain ⟨g, hg⟩ := exists_gt_of_UJ M τ hh
      rw [← hg]
      have hc : Continuous (M.rep τ (gm g)) := (M.rep τ (gm g)).continuous
      have hsub : (M.rep τ (gm g)) '' (Ksub M τ : Set (M.H τ)) ⊆ (Ksub M τ : Set (M.H τ)) := by
        rintro _ ⟨x, hx, rfl⟩; exact ksub_rep M τ (Formalism.IndefR.SchurOrthogonalityAlt.portHelper97d8f58c38b6 g) x hx
      have hv' : v ∈ closure (Ksub M τ : Set (M.H τ)) := by
        rwa [← Submodule.topologicalClosure_coe]
      have := image_closure_subset_closure_image hc ⟨v, hv', rfl⟩
      have h2 := closure_mono hsub this
      rw [← Submodule.topologicalClosure_coe] at h2
      exact h2) with h | h
  · exfalso
    have hmem : ((w0 : M.sm τ) : M.H τ) ∈ (Ksub M τ).topologicalClosure := by
      apply Submodule.le_topologicalClosure
      refine Submodule.subset_span ⟨1, one_uh τ, w0, ?_⟩
      rw [Formalism.IndefR.Eqv.KerDiag.portHelper8f883818cedd M τ, ContinuousLinearMap.one_apply]
    rw [h, Submodule.mem_bot] at hmem
    exact hw0 hmem
  · exact h
