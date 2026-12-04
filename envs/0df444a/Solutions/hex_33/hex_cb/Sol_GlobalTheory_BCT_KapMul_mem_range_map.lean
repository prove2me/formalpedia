-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.mem_range_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:57.889476+00:00
-- url     : https://prove2.me/submissions/402b990d-71e7-4217-9a1b-2541887d9975

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution {K R : Type} [Field K] [CommRing R] [Nontrivial R] {n : ℕ} (p : K →+* R) (x : GL (Fin n) R) :
    x ∈ (GeneralLinearGroup.map p : GL (Fin n) K →* GL (Fin n) R).range ↔ ∃ M : Matrix (Fin n) (Fin n) K, M.map p = x.val := by
  refine ⟨fun ⟨y, hy⟩ => ⟨y.val, hy ▸ rfl⟩, fun ⟨M, hM⟩ => ?_⟩
  have hd : M.det ≠ 0 := fun h0 => by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
    rw [← hM, show M.map p = p.mapMatrix M from rfl, ← RingHom.map_det, h0, map_zero] at h1
    exact not_isUnit_zero h1
  exact ⟨GeneralLinearGroup.mkOfDetNeZero M hd, Units.ext hM⟩
end GlobalTheory.BCT.KapMul
