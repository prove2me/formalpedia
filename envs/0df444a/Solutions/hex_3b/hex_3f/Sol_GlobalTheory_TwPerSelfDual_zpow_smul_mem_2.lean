-- Prove2me | solution 2 for GlobalTheory.TwPerSelfDual.zpow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:34:58.642592+00:00
-- url     : https://prove2.me/submissions/5cbe4806-9d97-45cf-a15b-c7a11caa6007

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocalStatement
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNotMemDvdLocallyAway
import Definitions.hex_d6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
import Theorems.hex_e1.hex_63.Thm_GlobalTheory_TwPerSelfDual_npow_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TwPerSelfDual
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.TwPerSelfDual
theorem _root_.solution (L : Submodule (𝓞 E) W) (c : ℕ) {k : ℤ} (hk : 0 ≤ k) {y : W} (hy : y ∈ L) :
    ((c : E) ^ k) • y ∈ L := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast]; exact npow_smul_mem L c n hy
end GlobalTheory.TwPerSelfDual
