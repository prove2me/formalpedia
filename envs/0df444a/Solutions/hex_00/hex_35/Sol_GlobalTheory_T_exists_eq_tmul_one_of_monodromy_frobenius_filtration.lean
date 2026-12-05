-- Prove2me | solution 1 for GlobalTheory.T.exists_eq_tmul_one_of_monodromy_frobenius_filtration
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:10:33.592461+00:00
-- url     : https://prove2.me/submissions/3bf2193d-53f4-4d7e-9c4b-2a9868a55fc8

import Mathlib
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqTmulOneOfMonodromyFrobeniusFiltration
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_76.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqTmulOneOfMonodromyFrobeniusFiltrationStatement
import Theorems.hex_bc.hex_e3.Thm_GlobalTheory_PMon_exists_eq_tmul_one_of_mon_phi_fil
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (ι : Bst P →ₐ[ℚ_[l]] P.R.BdR), (∀ b, ι (Polynomial.C b) = P.ιB b) → ∀ (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (z : V ⊗[ℚ_[l]] Bst P), monV P ℚ_[l] V z = 0 → phiV P ℚ_[l] V z = z → LinearMap.lTensor V ι.toLinearMap z ∈ FilV (P.PD K) (LL := ℚ_[l]) (V := V) 0 → ∃ v : V, z = v ⊗ₜ[ℚ_[l]] (1 : Bst P) := by
  first | exact @GlobalTheory.PMon.exists_eq_tmul_one_of_mon_phi_fil | exact GlobalTheory.PMon.exists_eq_tmul_one_of_mon_phi_fil | (intros; apply GlobalTheory.PMon.exists_eq_tmul_one_of_mon_phi_fil <;> assumption)
