-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:14.47038+00:00
-- url     : https://prove2.me/submissions/478a1ae7-da5c-45f5-af54-52a22bdd6071

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
import Theorems.hex_af.hex_57.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_form_of_eval
import Theorems.hex_f1.hex_d9.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_shift_zero
import Theorems.hex_88.hex_f4.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_smul_oneOn
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {N : LB X}
  (d : ℤ) {V : X.Opens} {ι : Type}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (hN : N.IsLB) (σ : ι → SecOn (pw N d) V)
    (hx : OperatorsCommute (ι := ι) (R := R) (A := fun t => SecOnR f (pw N (d * t)) V)
      fun j t => mulRight f (by ring) (σ j)) (i : ι)
    (hb : ∀ t : ℤ, Function.Surjective
      (mulRight (a := d * t) (c := d * (t + 1)) f (by ring) (σ i)))
    (r : ι → Γ(X, V))
    (hr : ∀ j (k : (pw N d).ι), GlobalTheory.LB.coord (σ j) k =
      rs X (inf_le_left : V ⊓ (pw N d).U k ≤ V) (r j) * GlobalTheory.LB.coord (σ i) k)
    (hs : Function.Surjective (MvPolynomial.eval₂Hom (cst f V) r)) (t : ℤ)
    (a : SecOnR f (pw N (d * t)) V) :
    ∃ (k n : ℕ) (Q : MvPolynomial ι R), Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of hx t a =
        Q • GrSum.of hx 0 (SecOnR.of f _ V (oneOn N (mul_zero d) V)) := by
  set one : SecOnR f (pw N (d * 0)) V := SecOnR.of f _ V (oneOn N (mul_zero d) V) with hone
  let μ : Γ(X, V) →+ GrSum hx := AddMonoidHom.mk' (fun c => GrSum.of hx 0 (c • one))
    (fun a b => by rw [add_smul, map_add])
  have hμ : ∀ c, μ c = GrSum.of hx 0 (c • one) := fun _ => rfl
  have hC : ∀ (a : R) (c : Γ(X, V)), μ (cst f V a * c) =
      (MvPolynomial.C a : MvPolynomial ι R) • μ c := by
    intro a c
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, hμ, hμ, mul_smul, ← SecOnR.smul_def, map_smul]
  have hr' : ∀ (j : ι) (c : Γ(X, V)), (MvPolynomial.X i : MvPolynomial ι R) • μ (r j * c) =
      (MvPolynomial.X j : MvPolynomial ι R) • μ c := by
    intro j c
    rw [hμ, hμ, GrSum.X_smul_of, GrSum.X_smul_of]
    congr 1
    refine SecOnR.ext fun (k : N.ι) => ?_
    let cd : ι → Γ(X, V ⊓ N.U k) := fun l => GlobalTheory.LB.coord (σ l) k
    change (rs X (inf_le_left : V ⊓ N.U k ≤ V) (r j * c) * (1 : Γ(X, V ⊓ N.U k))) * cd i =
      (rs X (inf_le_left : V ⊓ N.U k ≤ V) c * (1 : Γ(X, V ⊓ N.U k))) * cd j
    have hk : cd j = rs X (inf_le_left : V ⊓ N.U k ≤ V) (r j) * cd i := hr j k
    rw [hk, map_mul]
    ring
  obtain ⟨k, l, b, hkl, hab⟩ := exists_shift_zero hx i hb t a
  obtain ⟨c, hc⟩ := exists_smul_oneOn hN (mul_zero d) V ((SecOnR.of f _ V).symm b)
  obtain ⟨P, rfl⟩ := hs c
  obtain ⟨n₀, h⟩ := exists_form_of_eval (cst f V) r μ i hC hr' P
  obtain ⟨Q, hQ, hQe⟩ := h n₀ le_rfl
  have hb' : GrSum.of hx 0 b = μ (MvPolynomial.eval₂Hom (cst f V) r P) := by
    rw [hμ]; congr 1; exact hc.symm
  have h1 : μ 1 = GrSum.of hx 0 one := by rw [hμ, one_smul]
  refine ⟨n₀ + k, l + n₀, MvPolynomial.X i ^ l * Q, ?_, ?_, ?_⟩
  · exact (MvPolynomial.isHomogeneous_X_pow (R := R) i l).mul hQ
  · push_cast; omega
  · rw [pow_add, mul_smul, hab, hb', smul_comm, hQe, h1, mul_smul]
end GlobalTheory.CompanionTheory.FormalAlg.Lift
