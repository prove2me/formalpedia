-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.form_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:43.689464+00:00
-- url     : https://prove2.me/submissions/8d392364-aff6-4c52-9ac6-69cd154d7870

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_66.hex_67.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_red_secMulOn
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_CompanionTheory_FormalAlg_pullPow_isGen
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_GrSum_of_mem_grading
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_T_thickening_affine_preimage
import Theorems.hex_c0.hex_b4.Thm_GlobalTheory_T_thickening_cech_restriction_commutes
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GrSum.map_of



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
  (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e)))
  (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen) (d : ℤ) {ι : Type}
  (D : ∀ e, Finset ι → (Y e).left.Opens) (hDβ : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S)
  (S : Finset ι) (hDa : ∀ e, IsAffineOpen (D e S))
  (sh : ∀ e (_ : ι), SecOn (pw (N e) d) (D e S))
  (hshp : ∀ e j, red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) d e S (SecOnR.of _ _ _ (sh (e + 1) j)) =
    SecOnR.of _ _ _ (sh e j))
  (hc : ∀ e, OperatorsCommute (ι := ι) (R := R) (A := fun t => Tm I Y N D d e t S)
    fun j t => mulT I Y N D d e t S (sh e j))
include hshp hDa
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (i : ι) (e : ℕ)
    (ih : ∀ (t : ℤ) (a : Tm I Y N D d e t S), ∃ (k n : ℕ) (Q : MvPolynomial ι R)
      (w : Tm I Y N D d e (n : ℤ) S), Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      w ∈ I • (⊤ : Submodule R (Tm I Y N D d e (n : ℤ) S)) ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of (hc e) t a =
        Q • GrSum.of (hc e) 0 (oneT I Y N D d e S) + GrSum.of (hc e) (n : ℤ) w)
    (t : ℤ) (a : Tm I Y N D d (e + 1) t S) :
    ∃ (k n : ℕ) (Q : MvPolynomial ι R) (w : Tm I Y N D d (e + 1) (n : ℤ) S),
      Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      w ∈ I • (⊤ : Submodule R (Tm I Y N D d (e + 1) (n : ℤ) S)) ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of (hc (e + 1)) t a =
        Q • GrSum.of (hc (e + 1)) 0 (oneT I Y N D d (e + 1) S) +
          GrSum.of (hc (e + 1)) (n : ℤ) w := by
  let ρ : ∀ n : ℤ, Tm I Y N D d (e + 1) n S →ₗ[R] Tm I Y N D d e n S := fun n =>
    red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) (d * n) e S
  have hred : ∀ n : ℤ, Function.Surjective (ρ n) ∧
      LinearMap.ker (ρ n) = I ^ (e + 1) • ⊤ := fun n =>
    GlobalTheory.T.thickening_affine_preimage R I Y β hβ (fun e => pw (N e) (d * n)) (fun e => pullPow (v e) (d * n))
      (fun e => ⟨isLB_pw (hN e).1 _, pullPow_isGen (v e) _ (hN e).2⟩) e (D (e + 1) S) (D e S)
      (hDβ e S) (hDa (e + 1))
  have hφ : ∀ (j : ι) (n : ℤ) (x : Tm I Y N D d (e + 1) n S),
      ρ (n + 1) (mulT I Y N D d (e + 1) n S (sh (e + 1) j) x) =
        mulT I Y N D d e n S (sh e j) (ρ n x) := by
    intro j n x
    have := red_secMulOn R I Y β hβ N v hN ι D (fun e S => (hDβ e S).ge) (d * n) d (d * (n + 1))
      (by ring) e S ((SecOnR.of _ _ _).symm x) (sh (e + 1) j)
    rw [hshp e j] at this
    exact this
  have hone : ρ 0 (oneT I Y N D d (e + 1) S) = oneT I Y N D d e S :=
    GlobalTheory.T.thickening_cech_restriction_commutes R I Y β hβ N v hN ι D (fun e S => (hDβ e S).ge) (d * 0) (mul_zero d) e S
  obtain ⟨k, n, Q, w, hQ, hk, hw, he⟩ := ih t (ρ t a)
  obtain ⟨w', hw', rfl⟩ : ∃ w' ∈ I • (⊤ : Submodule R (Tm I Y N D d (e + 1) (n : ℤ) S)),
      ρ n w' = w := by
    have : (I • (⊤ : Submodule R (Tm I Y N D d (e + 1) (n : ℤ) S))).map (ρ n) = I • ⊤ := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 (hred n).1]
    rw [← this] at hw
    exact hw
  let G := GrSum.map (hc (e + 1)) (hc e) ρ hφ
  have h1 : (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of (hc (e + 1)) t a ∈
      GrSum.grading (hc (e + 1)) (n : ℤ) := by
    have := grSMul_mem (GrSum.grading (hc (e + 1)))
      (mem_polyGrading_natCast.2 (MvPolynomial.isHomogeneous_X_pow (R := R) i k))
      (GrSum.of_mem_grading (hc (e + 1)) t a)
    rwa [show t + (k : ℤ) = n by omega] at this
  have h2 : Q • GrSum.of (hc (e + 1)) 0 (oneT I Y N D d (e + 1) S) ∈
      GrSum.grading (hc (e + 1)) (n : ℤ) := by
    have := grSMul_mem (GrSum.grading (hc (e + 1))) (mem_polyGrading_natCast.2 hQ)
      (GrSum.of_mem_grading (hc (e + 1)) 0 (oneT I Y N D d (e + 1) S))
    rwa [zero_add] at this
  obtain ⟨z, hz⟩ := sub_mem (sub_mem h1 h2) (GrSum.of_mem_grading (hc (e + 1)) (n : ℤ) w')
  have hGz : GrSum.of (hc e) (n : ℤ) (ρ n z) = 0 := by
    have := congrArg G hz
    rw [show G (GrSum.of (hc (e + 1)) (n : ℤ) z) = GrSum.of (hc e) (n : ℤ) (ρ n z) from
      GrSum.map_of _ _ _ _ _ _] at this
    rw [this, map_sub, map_sub, map_smul, map_smul]
    rw [show G (GrSum.of (hc (e + 1)) t a) = GrSum.of (hc e) t (ρ t a) from
        GrSum.map_of _ _ _ _ _ _,
      show G (GrSum.of (hc (e + 1)) 0 (oneT I Y N D d (e + 1) S)) =
        GrSum.of (hc e) 0 (ρ 0 (oneT I Y N D d (e + 1) S)) from GrSum.map_of _ _ _ _ _ _,
      show G (GrSum.of (hc (e + 1)) (n : ℤ) w') = GrSum.of (hc e) (n : ℤ) (ρ n w') from
        GrSum.map_of _ _ _ _ _ _, hone, he]
    abel
  have hz0 : ρ n z = 0 :=
    GrSum.of_injective (hc e) (n : ℤ) (hGz.trans (map_zero _).symm)
  have hzI : z ∈ I • (⊤ : Submodule R (Tm I Y N D d (e + 1) (n : ℤ) S)) := by
    have h3 : z ∈ LinearMap.ker (ρ n) := hz0
    rw [(hred n).2] at h3
    exact Submodule.smul_mono_left (Ideal.pow_le_self (by omega)) h3
  refine ⟨k, n, Q, w' + z, hQ, hk, add_mem hw' hzI, ?_⟩
  rw [map_add, hz]
  abel
end GlobalTheory.CompanionTheory.FormalAlg.Lift
