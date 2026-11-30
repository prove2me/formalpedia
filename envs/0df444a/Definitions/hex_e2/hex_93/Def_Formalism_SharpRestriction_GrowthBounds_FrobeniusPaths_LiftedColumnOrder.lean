-- Prove2me | Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:17:56.431674+00:00
-- url     : https://prove2.me/theorems/e2933a5a-5c55-57c4-bd95-b5cdf5042e6e
-- title:
--   Lifted Column Order
-- statement:
--   Definitions and structural lemmas for Lifted Column Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnOrder.lean

import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a0.hex_09.Thm_Formalism_MainNotions_LemmaBAlt_Lam_contr
import Theorems.hex_60.hex_77.Thm_Formalism_MainNotions_LemmaBAlt_Lam_empty
import Theorems.hex_bb.hex_71.Thm_Formalism_MainNotions_LemmaBAlt_Lam_map
import Theorems.hex_b0.hex_79.Thm_Formalism_MainNotions_LemmaBAlt_Lam_mul
import Theorems.hex_2f.hex_41.Thm_Formalism_MainNotions_LemmaBAlt_Lam_one
import Theorems.hex_2c.hex_76.Thm_Formalism_MainNotions_LemmaBAlt_Lam_wedge
import Theorems.hex_2d.hex_54.Thm_Formalism_MainNotions_LemmaBAlt_step1
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Build
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}
def phiS (N r K : ℕ) (s : ℤ) : WF p f →+* MvPolynomial (Fin N × Fin (r + K)) O := C.comp (psiO p f O s)
def FrobCong : Prop :=
  ∀ (s s' : ℤ), s ≤ s' → ∀ β : WF p f, ∃ τ : WF p f,
    (sigPow p f s β) ^ (p ^ (s' - s).toNat) - sigPow p f s' β = (p : WF p f) * τ
variable {p f O}
lemma phiS_cong (hF : FrobCong p f) (s s' : ℤ) (hs : s ≤ s') (β : WF p f) :
    ((p : ℕ) : MvPolynomial (Fin N × Fin (r + K)) O) ∣
      (phiS p f O N r K s β) ^ (p ^ (s' - s).toNat) - phiS p f O N r K s' β := by
  obtain ⟨τ, hτ⟩ := hF s s' hs β
  refine ⟨C (algebraMap (WF p f) O τ), ?_⟩
  have := congrArg (fun x => (C (algebraMap (WF p f) O x) : MvPolynomial (Fin N × Fin (r + K)) O)) hτ
  simpa [phiS, psiO] using this
lemma map_inv_one (φ : WF p f →+* MvPolynomial (Fin N × Fin (r + K)) O)
    (M M' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (h : M * M' = 1) : M.map φ * M'.map φ = 1 := by
  rw [← Matrix.map_mul, h]; exact Matrix.map_one _ (map_zero _) (map_one _)
lemma Lam_inv_one (φ : WF p f →+* MvPolynomial (Fin N × Fin (r + K)) O)
    (M M' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (h : M * M' = 1) :
    abelian₂ (M.map φ) * abelian₂ (M'.map φ) = 1 := by
  rw [← Lam_mul, map_inv_one φ M M' h, Lam_one]
def mkTS (hF : FrobCong p f) (S : UniformizedDVR p O) (hsq : S.SqP) (c : ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ)
    (pos : Fin N → ℤ) (ζ y : Fin N → Fin (r + K) → MvPolynomial (Fin N × Fin (r + K)) O)
    (M M' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (h1 : M * M' = 1) (h2 : M' * M = 1)
    (hw : ∀ (j : ℕ) (h : j < N), ((colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ 1 ≤ c) ∨
        (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ ¬ 1 ≤ c)) →
      Matrix.vecMul (ζ ⟨j, h⟩) (M.map (phiS p f O N r K (pos ⟨j, h⟩))) = y ⟨j, h⟩)
    (hc : ∀ (j : ℕ) (h : j < N), ((colH (mu ⟨j, by omega⟩) c < colH (mu ⟨j + 1, by omega⟩) c ∧ ¬ 1 ≤ c) ∨
        (colH (mu ⟨j + 1, by omega⟩) c < colH (mu ⟨j, by omega⟩) c ∧ 1 ≤ c)) →
      Matrix.mulVec (M'.map (phiS p f O N r K (pos ⟨j, h⟩))) (ζ ⟨j, h⟩) = y ⟨j, h⟩) :
    TS p (C S.w : MvPolynomial (Fin N × Fin (r + K)) O) c mu pos ζ y where
  T := fun s Kv => Matrix.vecMul Kv (abelian₂ (M.map (phiS p f O N r K s)))
  step := by
    intro j h Kv
    unfold colStep
    split_ifs with a1 a2 a3 a4
    · rw [Lam_wedge, hw j h (Or.inl ⟨a1, a2⟩)]
    · rw [Lam_contr _ _ (map_inv_one _ M M' h1), hc j h (Or.inl ⟨a1, a2⟩)]
    · rw [Lam_contr _ _ (map_inv_one _ M M' h1), hc j h (Or.inr ⟨a3, a4⟩)]
    · rw [Lam_wedge, hw j h (Or.inr ⟨a3, a4⟩)]
    · rfl
  base := by
    intro s J hJ
    classical
    simp only [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun I _ => ?_
    unfold extOne
    by_cases hI : I = ∅
    · subst hI; rw [Lam_empty _ J hJ]; simp
    · rw [if_neg hI]; simp
  pw := by
    intro s s' Kv o hs hd J
    have hW : (C S.w : MvPolynomial (Fin N × Fin (r + K)) O) ≠ 0 := by
      rw [Ne, C_eq_zero]; exact S.w_irr.ne_zero
    have hsq' : (C S.w : MvPolynomial (Fin N × Fin (r + K)) O) ^ 2 = ((p : ℕ) : MvPolynomial (Fin N × Fin (r + K)) O) := by
      rw [← C_pow, hsq, map_natCast]
    have := step1 p (Fact.out : p.Prime) (C S.w) hW hsq' (s' - s).toNat
      (abelian₂ (M.map (phiS p f O N r K s))) (abelian₂ (M'.map (phiS p f O N r K s)))
      (abelian₂ (M.map (phiS p f O N r K s'))) (abelian₂ (M'.map (phiS p f O N r K s')))
      (Lam_inv_one _ M M' h1) (Lam_inv_one _ M' M h2)
      (fun I J => by
        rw [← Lam_map, ← Lam_map]
        exact phiS_cong hF s s' hs _) Kv o hd J
    exact ⟨this.1, fun h => ⟨(this.2 h).1, fun hlt => (this.2 h).2 (by omega)⟩⟩
  inv := by
    intro s Kv o hd J
    have : Kv = Matrix.vecMul (Matrix.vecMul Kv (abelian₂ (M.map (phiS p f O N r K s))))
        (abelian₂ (M'.map (phiS p f O N r K s))) := by
      rw [Matrix.vecMul_vecMul, Lam_inv_one _ M M' h1, Matrix.vecMul_one]
    rw [this]
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.dvd_sum fun I _ => Dvd.dvd.mul_right (hd I) _
end Build
section Final
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}
def zetaL (w : O) (LL : LiftLetters (Fin N)) (g g' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (i : Fin N) :
    Fin (r + K) → MvPolynomial (Fin N × Fin (r + K)) O :=
  if LL.vec i then Matrix.vecMul (yO w LL i) ((g'⁻¹ * g).map (phiS p f O N r K (LL.pos i)))
  else Matrix.mulVec ((g⁻¹ * g').map (phiS p f O N r K (LL.pos i))) (yO w LL i)
end Final
end Formalism.MainNotions.LemmaBAlt


