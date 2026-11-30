-- Prove2me | solution 1 for PositivityTheory.KB.PrimeModuloFree.wsys_zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:12.871925+00:00
-- url     : https://prove2.me/submissions/05eddaa6-07e9-46b2-8386-50ad5a31bbc4

import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_ca.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_IsPrimCmap
import Mathlib
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_ExistsNsmulEqZeroOfTmul
import Definitions.hex_a4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PrimeModuloFree
open LargePrimeDiscriminant
namespace PositivityTheory.KB.PrimeModuloFree
theorem _root_.solution (hC : SChain) {R : Type} [CommRing R] {k j : ℕ} {a : ∀ n : ℕ, Chn (GL (Fin n) R) (k + 1) →ₗ[ℝ] ℝ}
    (ha : WSys R k j a) {l : ℕ} (hl : 0 < l) {n : ℕ} {z : Chn (GL (Fin n) R) (k + 1)} (hz : IsCyc z) :
    ∀ t, a (lev l n t) (zc R hl z t) = (∏ i ∈ Finset.range t, ((l : ℝ) ^ j - (l : ℝ) ^ (i + 2))) * a n z
  | 0 => by
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    rfl
  | t + 1 => by
    have hc := isCyc_zc hC R hl hz t
    have ih := solution hC ha hl hz t
    rw [Finset.prod_range_succ]
    change a (l * lev l n t) (cmap (psi R l (lev l n t)) (k + 1) (zc R hl z t) -
      ((l : ℝ) ^ (t + 2)) • cmap (stab R (lev l n t) (l * lev l n t) (Nat.le_mul_of_pos_left _ hl)) (k + 1)
        (zc R hl z t)) = _
    rw [map_sub, map_smul, ha.2.2 l (lev l n t) _ hl hc, ha.2.1 _ _ _ _ hc, ih]
    simp only [smul_eq_mul]
    ring
end PositivityTheory.KB.PrimeModuloFree
