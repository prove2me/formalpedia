-- Prove2me | solution 1 for Formalism.L2.Ker.hwC_single_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:47:30.173384+00:00
-- url     : https://prove2.me/submissions/f1ac0473-1ba1-476c-9f13-04c49e78fc6d

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_31.hex_00.Thm_Formalism_L2_Ker_lb_fockB_smul_right
import Theorems.hex_ff.hex_df.Thm_Formalism_L2_Ker_xiBr_ne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
namespace Formalism.L2.Ker
theorem _root_.solution {K : Type} [Field K] [CharZero K] {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n)
    (hI : Interlace hN lam sg) (hS : SameShift lam sg)
    (MO : ∀ v ∈ nablaSq K N lam, ∀ x ∈ nablaSq K N lam, IsHwRow hN sg v → IsHwRow hN sg x → x ≠ 0 → ∃ κ : K, v = κ • x)
    (RZ : ∀ p : MvPolynomial (Fin N × Fin N) K, ∃ v ∈ nablaSq K N lam, ∀ f ∈ nablaSq K N lam, fockB f v = fockB f p)
    (HW : ∀ p v : MvPolynomial (Fin N × Fin N) K, IsHwRow hN sg p → v ∈ nablaSq K N lam →
      (∀ f ∈ nablaSq K N lam, fockB f v = fockB f p) → IsHwRow hN sg v)
    (hP : IsHwRow hN sg (pOne K hN lam sg)) (hX : IsHwRow hN sg (xiBr K hN lam sg)) :
    ∃ κ : K, ∀ f ∈ nablaSq K N lam, fockB f (pOne K hN lam sg) = κ * fockB f (xiBr K hN lam sg) := by
  obtain ⟨v, hv, hvp⟩ := RZ (pOne K hN lam sg)
  obtain ⟨κ, hκ⟩ := MO v hv _ (xiBr_mem hN lam sg hI hS) (HW _ v hP hv hvp) hX (xiBr_ne hN lam sg hI hS)
  refine ⟨κ, fun f hf => ?_⟩
  rw [← hvp f hf, hκ, lb_fockB_smul_right]
end Formalism.L2.Ker
