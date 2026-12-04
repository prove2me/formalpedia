-- Prove2me | solution 1 for GlobalTheory.Pst.LetterDim.finrank_wdSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:48.697699+00:00
-- url     : https://prove2.me/submissions/85b1fa8a-b0b9-42a1-8eeb-9eb1101fcebb

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Theorems.hex_b5.hex_de.Thm_GlobalTheory_Pst_LetterDim_finrank_dual_letter
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_Pst_LetterDim_finrank_letterHom_comp
import Theorems.hex_db.hex_60.Thm_GlobalTheory_Pst_LetterDim_finrank_letterHom_frob
import Theorems.hex_fd.hex_78.Thm_GlobalTheory_Pst_LetterDim_sum_finrank_letterHom
import Theorems.hex_23.hex_03.Thm_GlobalTheory_Pst_LetterDim_const_of_invariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_a4.Thm_GlobalTheory_Pst_frobUr_bijective
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_Pst_isPst_iff
import Theorems.hex_ae.hex_48.Thm_GlobalTheory_Pst_phiD_bijective
import Theorems.hex_eb.hex_35.Thm_GlobalTheory_Pst_phiD_mulD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LetterDim
namespace GlobalTheory.Pst.LetterDim
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) (K LL : FinExt l) (V : Type)
    [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V]
    [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V) (hV : IsPst P ρ) :
    finrank ℂ (WDSpace P ι ρ) = finrank ↥LL.1 V := by
  have := LL.2
  have : FiniteDimensional ℚ_[l] V := Module.Finite.trans ↥LL.1 V
  have hfin := hV.finite
  let d : (↥LL.1 →ₐ[ℚ_[l]] Om l) → ℕ := fun s =>
    finrank (Om l) ↥(letterHom (mulD P ρ) (s : ↥LL.1 →+* Om l) (algebraMap ↥(MaximalUnramifiedExtension l) (Om l)))
  have hd : ∀ s t, d s = d t := const_of_invariant d
    (fun g hg s => (finrank_letterHom_comp (mulD P ρ) g.toRingEquiv _ _ _ _ (fun _ => rfl) hg).symm)
    (fun g hg s => (finrank_letterHom_frob (mulD P ρ) (phiD P ρ) phiD_bijective (frobUr l) (phiD_mulD P ρ)
      frobUr_bijective.2 _ _ ((algebraMap ↥(MaximalUnramifiedExtension l) (Om l)).comp (frobUr l : ↥(MaximalUnramifiedExtension l) →+* ↥(MaximalUnramifiedExtension l)))
      (fun _ => rfl)).trans
      (finrank_letterHom_comp (mulD P ρ) g.toRingEquiv _ _ _ _ (fun _ => rfl) hg).symm)
  have hsum : ∑ s, d s = finrank ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) :=
    letI : Module ↥(MaximalUnramifiedExtension l) ↥(Dpst P ρ) := inferInstanceAs (Module ↥(MaximalUnramifiedExtension l) (DpstUr P ρ))
    haveI : FiniteDimensional ↥(MaximalUnramifiedExtension l) ↥(Dpst P ρ) := hfin
    sum_finrank_letterHom (k := ℚ_[l]) (mulD P ρ) (fun _ _ => rfl) fun c x => Subtype.ext (by
      have : mulV P ↥LL.1 V (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) c) = algebraMap ℚ_[l] ↥LL.1 c • LinearMap.id :=
        end_ext P fun v b => by
          rw [mulV_tmul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, tmul_smul,
            LinearMap.smul_apply, algebraMap_smul, LinearMap.id_apply]
      rw [coe_mulD, this]
      rfl)
  have h1 : finrank ℂ (WDSpace P ι ρ) = d LL.1.val := by
    letI := algC ι LL
    rw [← Subspace.dual_finrank_eq, finrank_dual_letter]
    exact (finrank_letterHom_comp (mulD P ρ) ι _ _ _ _ (fun _ => rfl) (fun _ => rfl)).symm
  rw [Finset.sum_congr rfl fun s _ => hd s LL.1.val, Finset.sum_const, Finset.card_univ, AlgHom.card,
    ((isPst_iff P ρ).mp hV).2, ← Module.finrank_mul_finrank ℚ_[l] ↥LL.1 V, smul_eq_mul] at hsum
  rw [h1]
  exact Nat.eq_of_mul_eq_mul_left finrank_pos hsum
end GlobalTheory.Pst.LetterDim
