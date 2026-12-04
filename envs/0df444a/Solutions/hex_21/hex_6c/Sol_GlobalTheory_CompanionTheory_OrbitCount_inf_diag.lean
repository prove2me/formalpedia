-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.inf_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:52.871014+00:00
-- url     : https://prove2.me/submissions/3e95e9a8-f282-42df-abdd-d24fb230e0e5

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_9e.hex_d4.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_cj
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CompanionTheory_OrbitCount_mem_map_dg
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
    (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L) (y : H × H) :
    Δ ⊓ M.map (MulAut.conj y).toMonoidHom = ((Z ⊓ cj L y.1) ⊓ cj L y.2).map dg := by
  ext g
  have hc : g ∈ M.map (MulAut.conj y).toMonoidHom ↔
      y.1⁻¹ * g.1 * y.1 ∈ L ∧ y.2⁻¹ * g.2 * y.2 ∈ L := by
    have := mem_cj (L := M) (x := y) (g := g)
    rw [this, hM]
    rfl
  rw [Subgroup.mem_inf, hc, hΔ, mem_map_dg, Subgroup.mem_inf, Subgroup.mem_inf, mem_cj, mem_cj]
  constructor
  · rintro ⟨⟨e, hz⟩, h1, h2⟩
    exact ⟨e, ⟨hz, h1⟩, e ▸ h2⟩
  · rintro ⟨e, ⟨hz, h1⟩, h2⟩
    exact ⟨⟨e, hz⟩, h1, e ▸ h2⟩
end GlobalTheory.CompanionTheory.OrbitCount
