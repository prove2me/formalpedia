-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_X_pow_smul_eq_zero_of_resTot_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:55:03.11305+00:00
-- url     : https://prove2.me/submissions/f1255efb-5de0-43e0-bd2f-d93d2acd6bbc

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_65.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformKernel
import Theorems.hex_b3.hex_35.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_exists_X_pow_smul_of
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_3c.hex_8e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_exists_finset_sum
import Theorems.hex_f2.hex_96.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_of_injective
import Theorems.hex_a7.hex_d4.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_NSum_of_injective
import Theorems.hex_88.hex_5b.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_comp_resTot
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] (R : Type) [CommRing R] (g : ℕ) (ρ : Fin g → R) (T : ℕ → ℤ → Finset ι → Type) [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)] (res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S') (p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S) (mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S) (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S) fun j t => mm j e t S) (H : TowerAx ρ res p mm), (∀ e S j t (a : T e t S), S.Nonempty → res e t S (insert j S) (Finset.subset_insert j S) a = 0 → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι R) ^ k • GrSum.of (hc e S) t a = 0) → ∀ (S : Finset ι) (j : ι) (a : H.Tot hc S), S.Nonempty → H.resTot hc S (insert j S) (Finset.subset_insert j S) a = 0 → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι (MvPolynomial (Fin g) R)) ^ k • a = 0 := by
  intro ι _ R _ g ρ T _ _ res p mm hc H hyp S j a hS hres
  classical
  obtain ⟨s, hs⟩ := (H.ops hc S).exists_finset_sum a
  have hq : ∀ q : ℕ × ℤ, ∃ k : ℕ,
      (MvPolynomial.X j : MvPolynomial ι (MvPolynomial (Fin g) R)) ^ k •
        (H.ops hc S).of q.1 q.2 ((H.ops hc S).comp q.1 q.2 a) = 0 := by
    intro q
    have h0 : H.resK q.1 q.2 (Finset.subset_insert j S) ((H.ops hc S).comp q.1 q.2 a) = 0 := by
      rw [← TowerAx.comp_resTot, hres, map_zero]
    have h1 : res (q.1 + 1) q.2 S (insert j S) (Finset.subset_insert j S)
        ((H.ops hc S).comp q.1 q.2 a : T (q.1 + 1) q.2 S) = 0 := congrArg Subtype.val h0
    obtain ⟨k, hk⟩ := hyp (q.1 + 1) S j q.2 _ hS h1
    obtain ⟨t', b, e1, e2⟩ :=
      TowerAx.exists_X_pow_smul_of hc H S j k q.1 q.2 ((H.ops hc S).comp q.1 q.2 a)
    refine ⟨k, ?_⟩
    rw [e2] at hk
    have hb : b = 0 :=
      Subtype.ext (GrSum.of_injective (hc (q.1 + 1) S) t' (by rw [hk]; exact (map_zero _).symm))
    rw [e1, hb, map_zero]
  choose k hk using hq
  refine ⟨∑ q ∈ s, k q, ?_⟩
  rw [hs, Finset.smul_sum]
  refine Finset.sum_eq_zero fun q hqs => ?_
  obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := k)
    (fun _ _ => Nat.zero_le _) hqs)
  rw [hc', pow_add, mul_smul, hk, smul_zero]
end GlobalTheory.CompanionTheory.FormalAlg.Lift
