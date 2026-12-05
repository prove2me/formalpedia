-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.val_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:26:08.618988+00:00
-- url     : https://prove2.me/submissions/b26f1285-47dc-4c29-97b9-0cc53c8b634b

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_00.hex_bb.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_dlog_sub
import Theorems.hex_40.hex_f3.Thm_GlobalTheory_CompanionTheory_CocCls_dlog_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
variable {γ q l s 𝒱}
variable {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {n : ℕ} (d : RedIn γ' κ' γ l n)
variable {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* R) (lam : Λ₀ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
theorem solution (hl : l ≠ 0) (T : (TS γ q l s 𝒱).FullSubcategory) {v : T.obj.B} (hv : v - 1 ∈ T.obj.J) :
    Ideal.Quotient.factor (ln_le (n := n) q s 𝒱 (some (((1 : ℕ) : ℤ) + 1)) T)
      (CrystallineSemistableComparison.B.dlog (redδ T.obj T.property.1 n) (l * n) (Ideal.Quotient.mk _ v)) = Ideal.Quotient.mk _ (v - 1) := by
  rw [← CocCls.dlog_map (redδ_dp T.obj T.property.1 n) (l * n) hv]
  refine Ideal.Quotient.eq.2 ?_
  rcases eq_or_ne n 0 with rfl | hn
  · refine ln_le (n := 0) q s 𝒱 _ T ?_
    rw [lnT, pow_zero, Ideal.span_singleton_one]; trivial
  · exact Ideal.mem_sup_left (dlog_sub T.obj.δ (mul_ne_zero hl hn) hv)
