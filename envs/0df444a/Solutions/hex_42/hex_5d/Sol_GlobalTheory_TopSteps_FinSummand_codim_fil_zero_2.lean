-- Prove2me | solution 2 for GlobalTheory.TopSteps.FinSummand.codim_fil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:52.6912+00:00
-- url     : https://prove2.me/submissions/dd8d7d0b-7d49-4985-ad81-a28c46c1bedf

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsComplOfSaturated
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Theorems.hex_8c.hex_ea.Thm_GlobalTheory_TopSteps_FinSummand_codim_eq_card
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_df.hex_67.Thm_GlobalTheory_Cmp_SmallJumps_filV_anti
import Theorems.hex_c2.hex_03.Thm_GlobalTheory_Cmp_SmallJumps_filV_exh
import Theorems.hex_52.hex_f1.Thm_GlobalTheory_DeRhamSplit_finrank_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand
open Module TensorProduct
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  {ρ : Representation LL G V}
omit [TopologicalSpace G]
namespace GlobalTheory.TopSteps.FinSummand
theorem _root_.solution {n : ℕ} [NeZero n] (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (hemb : Function.Bijective emb)
    (hK : Function.Bijective (algebraMap K₀ K)) (hn : n = finrank Qp K)
    [Module.Finite LL ↥(DdR PD ρ)] (U : ZMod n → Multiset ℤ) (hU : ∀ i, HasJumps PD ρ (emb i) (U i)) :
    (finrank LL ↥(DdR PD ρ) : ℤ) - finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0) =
      ∑ i, (Multiset.card ((U i).filter (· < 0)) : ℤ) := by
  let E : K₀ ≃ₐ[Qp] K := AlgEquiv.ofBijective (IsScalarTower.toAlgHom Qp K₀ K) hK
  let e : ZMod n ≃ (K →ₐ[Qp] LL) := (Equiv.ofBijective emb hemb).trans (E.arrowCongr AlgEquiv.refl)
  have he : ∀ i x, e i (algebraMap K₀ K x) = emb i x := fun i x => by
    change emb i (E.symm (E x)) = emb i x
    rw [AlgEquiv.symm_apply_apply]
  letI : Fintype (K →ₐ[Qp] LL) := Fintype.ofEquiv _ e
  have hcard : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K := by
    rw [← Fintype.card_congr e, ZMod.card, hn]
  obtain ⟨h1, h2⟩ := GlobalTheory.DeRhamSplit.finrank_split PD hcard ρ
  rw [h1, h2 0, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  haveI : FiniteDimensional LL ↥(DdRE PD ρ (e i)) :=
    Submodule.finiteDimensional_of_le (S₂ := DdR PD ρ) inf_le_left
  exact codim_eq_card (FildR PD ρ (e i)) (DdRE PD ρ (e i))
    (fun a b hab => inf_le_inf_left _ (GlobalTheory.Cmp.SmallJumps.filV_anti PD hab)) (fun a => inf_le_left)
    (fun x hx => (GlobalTheory.Cmp.SmallJumps.filV_exh PD (LL := LL) x).imp fun _ ha => ⟨hx, ha⟩) (U i)
    (hU i (e i) (he i)) 0
end GlobalTheory.TopSteps.FinSummand
