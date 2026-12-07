-- Prove2me | solution 1 for GlobalTheory.semistable_class_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:54:37.408736+00:00
-- url     : https://prove2.me/submissions/dbcc91d4-d438-4958-892e-3daa6a2a5778

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_4e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleOfSemistableCoboundaryStatement
import Definitions.hex_ea.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActVdRMemTensorDeRhamFiltrationStatement
import Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantLogSemistableToDeRhamStatement
import Definitions.hex_7c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LTensorSemistableToDeRhamEquivariantStatement
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyFrobeniusSolutionFilStatement
import Definitions.hex_76.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqTmulOneOfMonodromyFrobeniusFiltrationStatement
import Definitions.hex_42.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocycleOfFrobeniusMonodromyPair
import Theorems.hex_e1.hex_7b.Thm_GlobalTheory_T_actVdR_mem_tensorDeRhamFiltration
import Theorems.hex_a1.hex_37.Thm_GlobalTheory_T_continuousCocycle_of_semistable_coboundary
import Theorems.hex_00.hex_35.Thm_GlobalTheory_T_exists_eq_tmul_one_of_monodromy_frobenius_filtration
import Theorems.hex_dc.hex_e9.Thm_GlobalTheory_T_exists_equivariant_log_semistable_to_deRham
import Theorems.hex_2d.hex_3f.Thm_GlobalTheory_T_exists_monodromy_frobenius_solution_fil
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_T_lTensor_semistable_to_deRham_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
namespace GlobalTheory
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [ContinuousAdd V] [ContinuousConstSMul ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V), (∀ v : V, Continuous fun g => ρ g v) → ∀ x ∈ Dst P ρ, ∀ y ∈ Dst P ρ, (l : ℚ_[l]) • phiV P ℚ_[l] V x - x = monV P ℚ_[l] V y → ∃ (z : V ⊗[ℚ_[l]] Bst P) (c : ↥(GK K) → V), c ∈ continuousCocycles ρ ∧ (∀ g, c g ⊗ₜ[ℚ_[l]] (1 : Bst P) = stRep P ρ g z - z) ∧ monV P ℚ_[l] V z = x := by
  intro l _ P AI T K V _ _ _ _ _ _ _ ρ hρ x hx y hy hxy
  obtain ⟨ι, hιC, hιact⟩ := GlobalTheory.T.exists_equivariant_log_semistable_to_deRham l P AI T
  obtain ⟨hιst, -, -⟩ := GlobalTheory.T.lTensor_semistable_to_deRham_equivariant l P ι hιC hιact K V ρ
  obtain ⟨z, hNz, hφz, hFz⟩ := GlobalTheory.T.exists_monodromy_frobenius_solution_fil l P AI T ι hιC K V x y hxy
  have hx' := (mem_Dst P ρ).mp hx
  have hy' := (mem_Dst P ρ).mp hy
  have hw : ∀ g : ↥(GK K), ∃ v : V, stRep P ρ g z - z = v ⊗ₜ[ℚ_[l]] (1 : Bst P) := by
    intro g
    refine GlobalTheory.T.exists_eq_tmul_one_of_monodromy_frobenius_filtration l P AI T ι hιC K V (stRep P ρ g z - z) ?_ ?_ ?_
    · rw [map_sub, ← Module.End.mul_apply, monV_stRep, Module.End.mul_apply, hNz, hx', sub_self]
    · have hφz' : phiV P ℚ_[l] V z = z + y := by rw [← hφz]; abel
      rw [map_sub, ← Module.End.mul_apply, phiV_stRep, Module.End.mul_apply, hφz', map_add, hy']
      abel
    · rw [map_sub, hιst]
      exact Submodule.sub_mem _ (GlobalTheory.T.actVdR_mem_tensorDeRhamFiltration l P K V ρ 0 g _ hFz) hFz
  choose c hc using hw
  have hc' : ∀ g, c g ⊗ₜ[ℚ_[l]] (1 : Bst P) = stRep P ρ g z - z := fun g => (hc g).symm
  exact ⟨z, c, GlobalTheory.T.continuousCocycle_of_semistable_coboundary l P AI T K V ρ hρ z c hc', hc', hNz⟩
end GlobalTheory
