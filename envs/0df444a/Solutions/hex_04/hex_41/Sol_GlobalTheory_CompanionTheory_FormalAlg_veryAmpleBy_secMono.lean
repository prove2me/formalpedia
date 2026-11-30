-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.veryAmpleBy_secMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:05.595597+00:00
-- url     : https://prove2.me/submissions/59fba2c2-2c74-40d1-becd-3590d5aad30b

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_3e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleTensorPowerSections
import Theorems.hex_8f.hex_bb.Thm_GlobalTheory_CompanionTheory_FormalAlg_mem_basicOpen_prod
import Theorems.hex_5d.hex_3c.Thm_GlobalTheory_CompanionTheory_FormalAlg_mem_nonzeroLocus_secMono
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_CompanionTheory_FormalAlg_secRatio_secMono_update
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_CompanionTheory_FormalAlg_mem_of_basicOpen
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_cd.hex_1c.Thm_GlobalTheory_CompanionTheory_FormalAlg_nonzeroLocus_secMono_const
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution : ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (L : LB X) (d D : ℤ) (k : ℕ) (h : d * k = D) (p : ℕ) (a : Fin (p + 1) → LB.Sec (pw L d)), L.IsLB → 1 ≤ k → VeryAmpleBy f (pw L d) a → ∀ (m : ℕ) (e : Fin (m + 1) ≃ (Fin k → Fin (p + 1))), VeryAmpleBy f (pw L D) (fun j => secMono h a (e j)) := by
  intro R _ X f L d D k h p a hL hk hva m e
  obtain ⟨hcov, hch⟩ := hva
  refine ⟨?_, fun j => ?_⟩
  · refine top_unique ?_
    rw [← hcov]
    refine iSup_le fun i => ?_
    rw [← nonzeroLocus_secMono_const h a i hk]
    refine le_trans ?_ (le_iSup _ (e.symm fun _ => i))
    simp only [Equiv.apply_symm_apply, le_refl]
  · beta_reduce
    let w : Fin k → Fin (p + 1) := e j
    let l₀ : Fin k := ⟨0, hk⟩
    obtain ⟨hU, r, hr, hsurj⟩ := hch (w l₀)
    obtain rfl : r = fun t => secRatio (a (w l₀)) (a t) := funext fun t => eq_secRatio _ _ (hr t)
    have hN : ∀ l, nonzeroLocus (secMono h a w) ≤ nonzeroLocus (a (w l)) := fun l y hy =>
      (mem_nonzeroLocus_secMono h a w hk y).1 hy l
    have hV : nonzeroLocus (secMono h a w) = X.basicOpen (∏ l, secRatio (a (w l₀)) (a (w l))) := by
      ext y
      constructor
      · intro hy
        refine (mem_basicOpen_prod Finset.univ _ (hN l₀ hy)).2 fun l _ => ?_
        rw [basicOpen_secRatio]
        exact ⟨hN l₀ hy, hN l hy⟩
      · intro hy
        have hy₀ := X.basicOpen_le _ hy
        refine (mem_nonzeroLocus_secMono h a w hk y).2 fun l => ?_
        have := (mem_basicOpen_prod Finset.univ _ hy₀).1 hy l (Finset.mem_univ l)
        rw [basicOpen_secRatio] at this
        exact this.2
    refine ⟨hV ▸ hU.basicOpen _, fun t => secRatio (secMono h a w) (secMono h a (e t)),
      fun t κ => secRatio_spec _ _ κ, fun z => ?_⟩
    let S := (MvPolynomial.eval₂Hom (cst f (nonzeroLocus (secMono h a w)))
      fun t => secRatio (secMono h a w) (secMono h a (e t))).range
    have hρ : ∀ v, secRatio (secMono h a w) (secMono h a v) ∈ S := fun v =>
      ⟨MvPolynomial.X (e.symm v), by simp⟩
    have hC : ∀ c : R, cst f (nonzeroLocus (secMono h a w)) c ∈ S := fun c =>
      ⟨MvPolynomial.C c, by simp⟩
    have h1 : ∀ x, resG X (hN l₀) x ∈ S := fun x => by
      obtain ⟨P, rfl⟩ := hsurj x
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.eval₂Hom_C]
        exact (rs_cst f (hN l₀) c).symm ▸ hC c
      | add P Q hP hQ =>
        rw [map_add, map_add]
        exact S.add_mem hP hQ
      | mul_X P t hP =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        refine S.mul_mem hP ?_
        rw [← secRatio_secMono_update h a w l₀ t (hN l₀)]
        exact hρ _
    obtain ⟨P, hP⟩ : z ∈ S := mem_of_basicOpen hU _ hV (hN l₀) S h1
      (∏ l, secRatio (secMono h a w) (secMono h a (Function.update w l (w l₀))))
      (S.prod_mem fun l _ => hρ _) (by
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun l _ => ?_
        rw [secRatio_secMono_update h a w l (w l₀) (hN l), mul_comm,
          secRatio_mul_secRatio _ _ _ (hN l₀) (hN l), secRatio_self, map_one]) z
    exact ⟨P, hP⟩
end GlobalTheory.CompanionTheory.FormalAlg
