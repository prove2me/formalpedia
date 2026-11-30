-- Prove2me | solution 1 for GlobalTheory.GlobEig.exists_root_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:59:16.705057+00:00
-- url     : https://prove2.me/submissions/87f33496-ee30-4c58-8159-cfc35854c250

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_02.hex_4a.Thm_GlobalTheory_GlobEig_isRoot_charpoly_of_isRoot_minpoly
import Theorems.hex_d2.hex_3e.Thm_GlobalTheory_GlobEig_norm_aut
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_GlobEig_rhoE_F
import Theorems.hex_01.hex_bd.Thm_GlobalTheory_GlobEig_charpoly_rhoE
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cf.hex_58.Thm_GlobalTheory_SumScalarVanishing_isRoot_charpoly_of_isRoot_minpoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.GlobEig
theorem _root_.solution (G : HTGroup p) (τ : G.F →+* PadicAlgCl p) (hτ : LiesOver G.Kq G.u τ)
    (x : G.C) (μ : PadicAlgCl p) (hμ : ((minpoly G.F x).map τ).IsRoot μ) :
    ∃ (i : Fin G.m) (ν : PadicAlgCl p), ‖ν‖ = ‖μ‖ ∧
      ((G.rho i x).charpoly.map (algebraMap (G.Fw i) (PadicAlgCl p))).IsRoot ν := by
  obtain ⟨i, σ, hσ⟩ := G.emb_all τ hτ
  refine ⟨i, σ.symm μ, ?_, ?_⟩
  · rw [← norm_aut σ, AlgEquiv.apply_symm_apply]
  · rw [← charpoly_rhoE]
    refine isRoot_charpoly_of_isRoot_minpoly (G.emb i) G.n_pos (rhoE G i) (rhoE_F G i) x _ ?_
    have key := Polynomial.hom_eval₂ (minpoly G.F x) (G.emb i)
      ((σ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p) (σ.symm μ)
    rw [← hσ] at key
    have e : ((σ : PadicAlgCl p ≃+* PadicAlgCl p) : PadicAlgCl p →+* PadicAlgCl p) (σ.symm μ) = μ :=
      σ.apply_symm_apply μ
    have hz : eval₂ τ μ (minpoly G.F x) = 0 := by rw [← eval_map]; exact hμ.eq_zero
    rw [e, hz] at key
    rw [IsRoot.def, eval_map]
    exact (map_eq_zero_iff _ σ.injective).1 key
end GlobalTheory.GlobEig
