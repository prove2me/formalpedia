-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.count.mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:42.002478+00:00
-- url     : https://prove2.me/submissions/aaed32c2-6d2a-41c8-9f3e-fd3d99227c23

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Theorems.hex_82.hex_b6.Thm_PositivityTheory_Rg_Rs_count_cen_zpow_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.count
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.count
theorem _root_.solution {γ : AdelicGLn.AdelicGL K n} (hγ : γ ∈ An.lat K n) :
    ∃ (γ₀ : GL (Fin n) K) (m : ℤ), γ = AdelicGLn.diagonal K n γ₀ * cen K n ^ m := by
  have : (Subgroup.zpowers (cen K n)).Normal := ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← cen_zpow_comm k g, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers _ k⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hγ
  obtain ⟨γ₀, rfl⟩ := MonoidHom.mem_range.1 hy
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact ⟨γ₀, m, rfl⟩
end PositivityTheory.Rg.Rs.count
