-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.exists_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:49.750537+00:00
-- url     : https://prove2.me/submissions/8fec11cc-c462-419d-8dff-1943d61ac9db

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_75.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVector
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_hform_cvK
import Theorems.hex_39.hex_1a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_cvK_surjective
import Theorems.hex_1a.hex_c8.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_cT_mul_apply
import Theorems.hex_db.hex_0f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_hform_single
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_de.Thm_GlobalTheory_Mem_ClassFinite_hform_single
import Theorems.hex_7d.hex_04.Thm_GlobalTheory_Member_RatElt_hform_single
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypUnit
variable {K : Type} [CommRing K] {M : ℕ}
variable (s : K →+* K) (A : Matrix (Fin M) (Fin M) K)
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypUnit
theorem _root_.solution (hs : ∀ e, s (s e) = e) (hA : ∀ i j, s (A j i) = A i j) (c : K)
    (x : Fin (M + 2) → K) (hx : IsUnit (x 0)) (hc : c + s c = hform s (hypOne A) x x) :
    ∃ g : GL (Fin (M + 2)) K, g ∈ Formalism.UG.UJ s (hypOne A) ∧
      ∀ v, (g : Matrix (Fin (M + 2)) (Fin (M + 2)) K).mulVec v = cvK s A c x v := by
  set C := LinearMap.toMatrix' (cvL s A c x) with hC
  have hmul : ∀ v, C.mulVec v = cvK s A c x v := fun v => by
    rw [hC, LinearMap.toMatrix'_mulVec]
    rfl
  have hunit : IsUnit C := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro w
    obtain ⟨v, hv⟩ := cvK_surjective s A c x hx (hx.map s) w
    exact ⟨v, (hmul v).trans hv⟩
  obtain ⟨g, hg⟩ := hunit
  refine ⟨g, ?_, fun v => by rw [hg, hmul]⟩
  show Formalism.UG.cT s (g : Matrix (Fin (M + 2)) (Fin (M + 2)) K) * hypOne A * g = hypOne A
  rw [hg]
  ext i j
  rw [cT_mul_apply]
  have hcol : ∀ k, (fun l => C l k) = cvK s A c x (Pi.single k 1) := fun k => by
    rw [← hmul, Matrix.mulVec_single_one]
    rfl
  rw [hcol, hcol, hform_cvK s A hs hA c x hx hc, hform_single]
end GlobalTheory.CompanionTheory.WeilSiegel.HypUnit
