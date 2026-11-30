-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.approx_YY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:54.774302+00:00
-- url     : https://prove2.me/submissions/ee606cac-8b70-40bf-ad1f-810f6252c4c5

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_16.hex_7d.Thm_GlobalTheory_NormSum_Expand_inc_int
import Theorems.hex_0f.hex_2f.Thm_GlobalTheory_NormSum_Expand_homL_std
import Theorems.hex_24.hex_97.Thm_GlobalTheory_NormSum_Expand_dif_smul
import Theorems.hex_44.hex_29.Thm_GlobalTheory_NormSum_Expand_approx_hom
import Theorems.hex_25.hex_a2.Thm_GlobalTheory_NormSum_Expand_closeTo_iff
import Theorems.hex_b4.hex_c8.Thm_GlobalTheory_NormSum_Expand_closeTo_add
import Theorems.hex_19.hex_c7.Thm_GlobalTheory_NormSum_Expand_closeTo_smul
import Theorems.hex_6f.hex_be.Thm_GlobalTheory_NormSum_Expand_closeTo_zero
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_c0.hex_af.Thm_GlobalTheory_NormSum_MovedTheta_inc_int
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {N N' : ℕ} (g : GL (Fin N) (AE D)) (g' : GL (Fin N') (AE D)) {L L'}
    (hL : Moves D g L) (hL' : Moves D g' L') (M : ℕ) (hM : 0 < M) {B : Matrix (Fin N') (Fin N) D.host.E}
    (hB : B ∈ YYl D (stdL D N) (stdL D N')) :
    ∃ B' ∈ YYl D L L', ∀ c ∈ cc, CloseTo D cc M g g' ((((c : D.host.K) : D.host.E)) • B)
      ((((c : D.host.K) : D.host.E)) • B') := by
  refine Submodule.span_induction (p := fun B _ => ∃ B' ∈ YYl D L L', ∀ c ∈ cc,
    CloseTo D cc M g g' ((((c : D.host.K) : D.host.E)) • B) ((((c : D.host.K) : D.host.E)) • B')) ?_ ?_ ?_ ?_ hB
  · rintro B ⟨a, ha, A, hA, rfl⟩
    obtain ⟨A', hA', h⟩ := approx_hom g g' hL hL' A (homL_std hA) M hM
    refine ⟨a • A', Submodule.subset_span ⟨a, ha, A', hA', rfl⟩, fun c hc => ?_⟩
    rw [closeTo_iff]
    intro i j
    obtain ⟨w, hw, e⟩ := h i j
    refine ⟨_, AddSubgroup.subset_closure ⟨c, hc, a, ha, w, hw, rfl⟩, ?_⟩
    rw [smul_smul, smul_smul, dif_smul, Matrix.smul_apply, e, smul_eq_mul]
    ring
  · exact ⟨0, zero_mem _, fun c _ => by rw [smul_zero]; exact closeTo_zero⟩
  · rintro A B _ _ ⟨A', hA', hA⟩ ⟨B', hB', hB⟩
    exact ⟨A' + B', add_mem hA' hB', fun c hc => by
      rw [smul_add, smul_add]; exact closeTo_add (hA c hc) (hB c hc)⟩
  · rintro r A _ ⟨A', hA', hA⟩
    refine ⟨r • A', Submodule.smul_mem _ r hA', fun c hc => ?_⟩
    have := closeTo_smul (hA c hc) _ (inc_int r)
    rw [smul_comm _ r A, smul_comm _ r A', ← algebraMap_smul D.host.E r, ← algebraMap_smul D.host.E r]
    exact this
end GlobalTheory.NormSum.Expand
