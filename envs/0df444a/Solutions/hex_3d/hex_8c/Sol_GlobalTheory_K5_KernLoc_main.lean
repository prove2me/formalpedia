-- Prove2me | solution 1 for GlobalTheory.K5.KernLoc.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:06:10.164769+00:00
-- url     : https://prove2.me/submissions/19f08aa1-cc99-4c67-8f93-27a8bb1bfcf4

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQRootPolyOfFixedGeometricStabilizerTauStatement
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterPowersOrthogonalGeometricInvariantStatement
import Definitions.hex_a5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePow
import Theorems.hex_6b.hex_e8.Thm_GlobalTheory_K5_KernLoc_kern_of
import Theorems.hex_ba.hex_ee.Thm_GlobalTheory_T_exists_qRoot_poly_of_fixed_geometric_stabilizer_tau
import Theorems.hex_e7.hex_14.Thm_GlobalTheory_T_isIntegral_coeffs_of_geometricInvariant_towerParameter_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.KernLoc
namespace GlobalTheory.K5.KernLoc
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ (T : Tower p Ω) (τ : Gal p Ω), τ ∈ Ggeo p Ω → (∀ n, τ (T.qq n) = T.ζ n * T.qq n) →
  ∀ (k N : ℕ) (w o : Ω), IsInt p w → (∀ g ∈ Ggeo p Ω ⊓ MulAction.stabilizer (Gal p Ω) (T.qq N), g w = w) →
  (∀ g ∈ Ggeo p Ω, g o = o) → Cong p k (τ w - w) o → Cong p k o 0 :=
  kern_of GlobalTheory.T.exists_qRoot_poly_of_fixed_geometric_stabilizer_tau GlobalTheory.T.isIntegral_coeffs_of_geometricInvariant_towerParameter_expansion
end GlobalTheory.K5.KernLoc
