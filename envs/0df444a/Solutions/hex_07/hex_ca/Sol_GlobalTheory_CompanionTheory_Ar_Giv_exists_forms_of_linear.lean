-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.exists_forms_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:08:06.396276+00:00
-- url     : https://prove2.me/submissions/59deb658-2b6e-466c-ae24-26bf0d08fab8

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {k R A : Type*} [Field k] [CommRing R] [AddCommGroup A] (σ₀ : k →+* R) {n : ℕ}
    (E : A →+ (Fin n → k)) (Λ : A →+ R)
    (hact : ∀ (c : k) (φ : A), ∃ φ' : A, E φ' = c • E φ ∧ Λ φ' = σ₀ c * Λ φ)
    (hker : ∀ φ, E φ = 0 → Λ φ = 0) :
    ∃ W : Fin n → R, ∀ φ, ∑ j, σ₀ (E φ j) * W j = Λ φ := by
  classical
  letI : Module k R := Module.compHom R σ₀
  have hsm : ∀ (c : k) (r : R), c • r = σ₀ c * r := fun _ _ => rfl
  have hwd : ∀ φ φ', E φ = E φ' → Λ φ = Λ φ' := fun φ φ' h => by
    have := hker (φ - φ') (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let V : Submodule k (Fin n → k) :=
    { carrier := Set.range E
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add E x y⟩
      zero_mem' := ⟨0, map_zero E⟩
      smul_mem' := by rintro c _ ⟨x, rfl⟩; obtain ⟨x', h, -⟩ := hact c x; exact ⟨x', h⟩ }
  let pre : V → A := fun w => Classical.choose w.2
  have hpre : ∀ w : V, E (pre w) = w := fun w => Classical.choose_spec w.2
  let L : V →ₗ[k] R :=
    { toFun := fun w => Λ (pre w)
      map_add' := fun w w' => by
        rw [← map_add]
        exact hwd _ _ (by rw [map_add, hpre, hpre, hpre]; rfl)
      map_smul' := fun c w => by
        obtain ⟨x', h, h'⟩ := hact c (pre w)
        rw [RingHom.id_apply, hsm, ← h']
        exact hwd _ _ (by rw [h, hpre, hpre]; rfl) }
  obtain ⟨G, hG⟩ := LinearMap.exists_extend L
  refine ⟨fun j => G (Pi.single j 1), fun φ => ?_⟩
  have h1 : E φ = ∑ j, E φ j • (Pi.single j 1 : Fin n → k) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : G (E φ) = Λ φ := by
    have h3 : G (E φ) = L ⟨E φ, φ, rfl⟩ := by
      rw [← hG]; rfl
    rw [h3]
    exact hwd _ _ (hpre _)
  rw [← h2]
  conv_rhs => rw [h1, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hsm]
end GlobalTheory.CompanionTheory.Ar.Giv
