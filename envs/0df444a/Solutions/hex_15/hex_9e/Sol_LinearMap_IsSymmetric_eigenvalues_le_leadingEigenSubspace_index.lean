-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_le_leadingEigenSubspace_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:36.878393+00:00
-- url     : https://prove2.me/submissions/7a701545-4523-4d1e-bbfa-edf8180c0256

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer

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
theorem _root_.solution {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (i.1 + 1)) :
    hT.eigenvalues hn i ≤
      hT.eigenvalues hn (Fin.castLE (Nat.succ_le_of_lt i.2) j) := by
  have hji : Fin.castLE (Nat.succ_le_of_lt i.2) j ≤ i := by
    exact Nat.lt_succ_iff.mp j.2
  exact hT.eigenvalues_antitone hn hji
end LinearMap.IsSymmetric
