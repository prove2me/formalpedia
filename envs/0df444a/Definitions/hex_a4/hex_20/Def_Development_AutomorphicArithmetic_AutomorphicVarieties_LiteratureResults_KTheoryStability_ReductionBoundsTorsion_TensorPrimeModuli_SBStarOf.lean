-- Prove2me | Definitions.hex_a4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:30:19.125229+00:00
-- url     : https://prove2.me/theorems/a42080e9-5941-5591-ad95-ded0e893e0f7
-- title:
--   SBStar Of
-- statement:
--   Definitions and structural lemmas for SBStar Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/SBStarOf.lean

import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_ca.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_IsPrimCmap
import Mathlib
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_ExistsNsmulEqZeroOfTmul
import Theorems.hex_76.hex_b1.Thm_PositivityTheory_KB_LargePrimeDiscriminant_isCyc_cmap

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
namespace PositivityTheory.KB
namespace PrimeModuloFree
open LargePrimeDiscriminant
def zc (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n m : ℕ} (z : Chn (GL (Fin n) R) m) :
    ∀ t : ℕ, Chn (GL (Fin (lev l n t)) R) m
  | 0 => z
  | t + 1 => cmap (psi R l (lev l n t)) m (zc R hl z t) -
      ((l : ℝ) ^ (t + 2)) • cmap (stab R (lev l n t) (l * lev l n t) (Nat.le_mul_of_pos_left _ hl)) m (zc R hl z t)
theorem isCyc_zc (hC : SChain) (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n k : ℕ}
    {z : Chn (GL (Fin n) R) (k + 1)} (hz : IsCyc z) : ∀ t, IsCyc (zc R hl z t)
  | 0 => hz
  | t + 1 => by
    have h := isCyc_zc hC R hl hz t
    have h1 : bd _ k (cmap (psi R l (lev l n t)) (k + 1) (zc R hl z t)) = 0 := isCyc_cmap hC _ h
    have h2 : bd _ k (cmap (stab R (lev l n t) (l * lev l n t) (Nat.le_mul_of_pos_left _ hl)) (k + 1)
      (zc R hl z t)) = 0 := isCyc_cmap hC _ h
    change bd (GL (Fin (l * lev l n t)) R) k (cmap (psi R l (lev l n t)) (k + 1) (zc R hl z t) -
      ((l : ℝ) ^ (t + 2)) • cmap (stab R (lev l n t) (l * lev l n t) (Nat.le_mul_of_pos_left _ hl)) (k + 1)
        (zc R hl z t)) = 0
    rw [map_sub, map_smul, h1, h2, smul_zero, sub_zero]
end PrimeModuloFree
end PositivityTheory.KB
end


