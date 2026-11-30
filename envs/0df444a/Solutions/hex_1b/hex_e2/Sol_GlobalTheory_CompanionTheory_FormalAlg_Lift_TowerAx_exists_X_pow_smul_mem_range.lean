-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.exists_X_pow_smul_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:17:07.969324+00:00
-- url     : https://prove2.me/submissions/24b86398-f42c-4b78-b30c-0713676cf91e

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_05.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformCokernel
import Theorems.hex_f1.hex_fb.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_mulTot_of
import Theorems.hex_8c.hex_2e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_mulTot_X_pow_smul
import Theorems.hex_3b.hex_5a.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_mulKer_res
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_resTot_of
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.resTot_of



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ} {ρ : Fin g → R}
  {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)]
  {res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S'}
  {p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S}
  {mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S}
open GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
variable (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S)
  fun j t => mm j e t S)
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
theorem _root_.solution (H : TowerAx ρ res p mm)
    (hyp : ∀ e S j t (b : T e t (insert j S)), S.Nonempty → ∃ (k : ℕ) (t' : ℤ) (a : T e t' S),
      GrSum.of (hc e (insert j S)) t' (res e t' S (insert j S) (Finset.subset_insert j S) a) =
        (MvPolynomial.X j : MvPolynomial ι R) ^ k • GrSum.of (hc e (insert j S)) t b)
    (S : Finset ι) (j : ι) (hS : S.Nonempty) (e : ℕ) (t : ℤ) (w : T (e + 1) t (insert j S))
    (hw : w ∈ Ideal.span (Set.range ρ) ^ (e + 1) • (⊤ : Submodule R (T (e + 1) t (insert j S)))) :
    ∃ (h : w ∈ Ks p e t (insert j S)) (k : ℕ),
      (MvPolynomial.X j : MvPolynomial ι (MvPolynomial (Fin g) R)) ^ k •
          (H.ops hc (insert j S)).of e t ⟨w, h⟩ ∈
        LinearMap.range (H.resTot hc S (insert j S) (Finset.subset_insert j S)) := by
  have hS' : (insert j S).Nonempty := Finset.insert_nonempty j S
  induction hw using Submodule.smul_induction_on' with
  | smul r hr y _ =>
    obtain ⟨k, t', a, hk⟩ := hyp (e + 1) S j t y hS
    refine ⟨(H.mulKer e t _ hS' r hr y).2, k, (H.ops hc S).of e t' (H.mulKer e t' S hS r hr a), ?_⟩
    have h1 := congrArg (H.mulTot hc e (insert j S) hS' r hr) hk
    rw [mulTot_X_pow_smul, mulTot_of, mulTot_of, mulKer_res H e t' (Finset.subset_insert j S) hS]
      at h1
    rw [resTot_of]
    exact h1
  | add x _ y _ hx hy =>
    obtain ⟨hx', k₁, hk₁⟩ := hx
    obtain ⟨hy', k₂, hk₂⟩ := hy
    refine ⟨add_mem hx' hy', k₁ + k₂, ?_⟩
    have hsum : (H.ops hc (insert j S)).of e t ⟨x + y, add_mem hx' hy'⟩ =
        (H.ops hc (insert j S)).of e t ⟨x, hx'⟩ + (H.ops hc (insert j S)).of e t ⟨y, hy'⟩ :=
      map_add ((H.ops hc (insert j S)).of e t) ⟨x, hx'⟩ ⟨y, hy'⟩
    rw [hsum, smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_smul]
      exact Submodule.smul_mem _ _ hk₁
    · rw [pow_add, mul_smul]
      exact Submodule.smul_mem _ _ hk₂
end GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx
