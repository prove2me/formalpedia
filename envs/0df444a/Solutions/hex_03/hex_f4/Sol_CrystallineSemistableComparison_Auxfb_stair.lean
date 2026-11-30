-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfb.stair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:16.879326+00:00
-- url     : https://prove2.me/submissions/4aa5135b-10cc-4cc2-ae32-a249c86de7ff

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Theorems.hex_e2.hex_5e.Thm_CrystallineSemistableComparison_Auxfb_zsm_cancel
import Theorems.hex_e2.hex_92.Thm_P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfb
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.Auxfb
theorem _root_.solution (K : DCx.{w} R) (s : R) (N : ℕ)
    (hex : ∀ p q, p + q + 1 = N → ExactUpTo s (K.dv p q) (K.dv p (q + 1)))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T N) (hD : ∀ p q, K.D x p (q + 1) = 0) :
    ∀ k, k ≤ N → ∃ y : ∀ p q, K.X p q, (∀ p q, p + q + 1 ≠ N → y p q = 0) ∧
      ∀ p q, N - k < q → (s ^ k • x - K.D y) p q = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, fun _ _ _ => rfl, fun p q hq => ?_⟩
    simp only [pow_zero, one_smul, map_zero, sub_zero]
    exact hx p q (by omega)
  | succ k ih =>
    intro hk
    obtain ⟨y, hy, hs⟩ := ih (by omega)
    set x' := s ^ k • x - K.D y with hx'
    have hx'T : x' ∈ K.T N := Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (Dmem' K N y hy)
    have hDx' : ∀ p q, K.D x' p (q + 1) = 0 := by
      intro p q
      rw [hx', map_sub, K.DD, sub_zero, map_smul]
      simp [hD p q]
    obtain ⟨r, hr⟩ : ∃ r, N = k + r + 1 := ⟨N - k - 1, by omega⟩
    have hv : K.dv k (r + 1) (x' k (r + 1)) = 0 := by
      have h1 := hDx' k (r + 1)
      rw [DCx.D_apply] at h1
      have h2 : K.Dh x' k (r + 1 + 1) = 0 := by
        rcases k with _ | a
        · rfl
        · show K.dh a (r + 1 + 1) (x' a (r + 1 + 1)) = 0
          rw [hs a (r + 1 + 1) (by omega), map_zero]
      rw [h2, zero_add] at h1
      exact zsm_cancel k _ h1
    obtain ⟨w, hw⟩ := hex k r (by omega) _ hv
    refine ⟨s • y + (-1 : ℤ) ^ k • K.sgl k r w, fun p q hpq => ?_, fun p q hq => ?_⟩
    · show s • y p q + (-1 : ℤ) ^ k • K.sgl k r w p q = 0
      rw [hy p q hpq, K.sgl_ne w (by omega)]
      simp
    · have hsq : ((-1 : ℤ) ^ k * (-1) ^ k) = 1 := by rw [← mul_pow]; simp
      have e : s ^ (k + 1) • x - K.D (s • y + (-1 : ℤ) ^ k • K.sgl k r w) =
          s • x' - (-1 : ℤ) ^ k • K.sgl (k + 1) r (K.dh k r w) - K.sgl k (r + 1) (s • x' k (r + 1)) := by
        rw [map_add, map_smul, map_zsmul, K.D_sgl, hw, hx', smul_add, smul_smul ((-1 : ℤ) ^ k), hsq, one_smul,
          pow_succ', mul_smul, smul_sub]
        abel
      rw [e]
      simp only [Pi.sub_apply, Pi.smul_apply]
      rw [K.sgl_ne (K.dh k r w) (Or.inr (by omega) : p ≠ k + 1 ∨ q ≠ r), smul_zero, sub_zero]
      by_cases hq1 : q = r + 1
      · subst hq1
        by_cases hp : p = k
        · subst hp; rw [K.sgl_self, sub_self]
        · rw [hx'T p (r + 1) (by omega), K.sgl_ne _ (Or.inl hp)]; simp
      · rw [show x' p q = 0 from hs p q (by omega), K.sgl_ne _ (Or.inr hq1)]; simp
end CrystallineSemistableComparison.Auxfb
