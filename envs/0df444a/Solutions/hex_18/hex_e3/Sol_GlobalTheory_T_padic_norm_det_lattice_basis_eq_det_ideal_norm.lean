-- Prove2me | solution 1 for GlobalTheory.T.padic_norm_det_lattice_basis_eq_det_ideal_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:05.933619+00:00
-- url     : https://prove2.me/submissions/39b6bf30-b76e-46e0-b11f-eef3e51762cb

import Mathlib
import Definitions.hex_ad.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormDetLatticeBasisEqDetIdealNorm
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_51.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormDetLatticeBasisEqDetIdealNormStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_64.hex_11.Thm_GlobalTheory_DetBasisNorm_norm_det_eq_nrmId


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.Host GlobalTheory.KerJ NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (τ : D.what₂.Tau) (N : ℕ) (L0 L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (B : Matrix (Fin N) (Fin N) ℂ_[p]), (∀ x, x ∈ L0 ↔ ∀ k, IsIntegral ℤ (x k)) → B.det ≠ 0 → (∀ x ∈ L, ∀ a, ‖(B⁻¹.mulVec fun i => tauEmb D lam τ (x i)) a‖ ≤ 1) → (∀ a, ∃ (n : ℕ) (r : Fin n → ℂ_[p]) (x : Fin n → Fin N → D.host.E), (∀ k, ‖r k‖ ≤ 1) ∧ (∀ k, x k ∈ L) ∧ ∀ i, B i a = ∑ k, r k * tauEmb D lam τ (x k i)) → ‖B.det‖ = nrmId D lam τ (detId D L0 L) := by
  first | exact @GlobalTheory.DetBasisNorm.norm_det_eq_nrmId | exact GlobalTheory.DetBasisNorm.norm_det_eq_nrmId | (intros; apply GlobalTheory.DetBasisNorm.norm_det_eq_nrmId <;> assumption)
end _root_.GlobalTheory.T
