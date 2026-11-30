-- Prove2me | solution 1 for GlobalTheory.SgInf.Afun_isSPsiEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:10:58.929244+00:00
-- url     : https://prove2.me/submissions/c3dbace4-132e-4150-86af-cdef3989cc5f

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_20.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalEquivariantUnipotentCharacter
import Theorems.hex_bb.hex_10.Thm_GlobalTheory_T_besselForm_converges_equivariant_hermitian
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_T_besselSubgroupRepTwisted_isUnitaryRep
import Theorems.hex_81.hex_12.Thm_GlobalTheory_T_bessel_subgroups_closed_unitaryW_compact
import Theorems.hex_c3.hex_10.Thm_GlobalTheory_T_smooth_vectors_dense_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
namespace GlobalTheory.SgInf
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)), Std σ w a μG d → Side z π μS → ∀ u ∈ DD σ w, ∀ v ∈ DD σ w, ∀ ξ : Wp, IsSPsiEquiv z (psiGen k r z c) π (Afun (psiGen k r z c) π μS σ u v ξ) := by
  intro k r H _ _ _ Wp _ _ _ _ σ w a μG d z c π μS hStd hSide u hu v hv ξ
  intro h hh m hm g hg
  have hRep : IsURepOn (GG k r) σ := hStd.2.1
  have hDec : Decay σ (DD σ w) a := hStd.2.2.2.2.2.2.2.1
  have hz : inWb k r z := hSide.1
  have hT : 0 < Tz k r z := hSide.2.1
  have hπ : IsURepOn (UWset k r z) π := hSide.2.2.1
  have hCl := GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z hz hT
  have hSsub : Sset k r z ⊆ GG k r := hCl.2.2.2.1.1
  have hhm : h * m ∈ Sset k r z := ⟨h, hh, m, hm, rfl⟩
  have hstab := (GlobalTheory.T.smooth_vectors_dense_invariant k r σ w hRep).1
  have hgu : σ g u ∈ DD σ w := hstab g hg u hu
  have hmul : σ (h * m * g) = (σ (h * m)).comp (σ g) := hRep.1.2 _ (hSsub hhm) _ hg
  have hD1 := (GlobalTheory.T.besselForm_converges_equivariant_hermitian k r σ w a μG d z c π μS hStd hSide (DD σ w : Set H)
    (fun g hg v hv => hstab g hg v hv) hDec (σ g u) hgu v hv).2.1 (h * m) hhm
  have hPi := ((GlobalTheory.T.besselSubgroupRepTwisted_isUnitaryRep k r z c π hz hT hπ).1 h hh m hm).2
  unfold Afun
  rw [hmul, ContinuousLinearMap.comp_apply, hD1.1, hPi]
  rfl
end GlobalTheory.SgInf
