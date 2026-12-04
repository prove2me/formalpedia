-- Prove2me | solution 1 for GlobalTheory.BranchFormula.brAt_eq_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:50:49.88861+00:00
-- url     : https://prove2.me/submissions/15fb3307-12b0-4ec8-ab9e-a08b352634d6

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EquivariantMapEqSmul
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonnegSubOfLt
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Theorems.hex_52.hex_cc.Thm_GlobalTheory_BranchFormula_brStd_rhoK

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
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
namespace GlobalTheory.BranchFormula
theorem _root_.solution {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
    {lam : ι → DomWeight N} {sg : ι → DomWeight n} (hI : ∀ τ, Interlace hN (lam τ) (sg τ))
    (hS : ∀ τ, SameShift (lam τ) (sg τ)) (g : ι → GL (Fin n) K) (g' : ι → GL (Fin N) K) (t : ι → K) (ht : ∀ τ, t τ ≠ 0)
    (h : ∀ τ, IsBlock hN (g' τ : Matrix (Fin N) (Fin N) K) (g τ : Matrix (Fin n) (Fin n) K) (t τ)) (G : VV K lam) :
    brStd hN lam sg (rhoK lam g'⁻¹ G) = rhoK sg g⁻¹ (brAt hN lam sg t G) := by
  have h1 := brStd_rhoK hN hI hS g g' t h (rhoK lam g'⁻¹ G)
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h1
  rw [brAt, LinearMap.smul_apply, h1, smul_smul, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun τ _ => by rw [← zpow_add₀ (ht τ), neg_add_cancel, zpow_zero], one_smul,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
end GlobalTheory.BranchFormula
