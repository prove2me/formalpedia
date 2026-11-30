-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_zero_eq_courantFischerMinMax_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:40.149097+00:00
-- url     : https://prove2.me/submissions/9bef4b0b-5609-4b5e-ada3-761ae0138c77

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_cf.hex_33.Thm_LinearMap_courantFischerMinMax_finrank
import Theorems.hex_52.hex_62.Thm_LinearMap_IsSymmetric_eigenvalues_zero_eq_iSup_rayleighQuotient

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 = LinearMap.courantFischerMinMax T (n + 1) := by
  calc
    hT.eigenvalues hn 0 =
        ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_zero_eq_iSup_rayleighQuotient hn
    _ = LinearMap.courantFischerMinMax T (finrank 𝕜 E) := by
      rw [LinearMap.courantFischerMinMax_finrank]
    _ = LinearMap.courantFischerMinMax T (n + 1) := by
      rw [hn]
end LinearMap.IsSymmetric
