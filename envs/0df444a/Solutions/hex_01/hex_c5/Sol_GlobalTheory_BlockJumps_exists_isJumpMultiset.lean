-- Prove2me | solution 1 for GlobalTheory.BlockJumps.exists_isJumpMultiset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:22.075866+00:00
-- url     : https://prove2.me/submissions/b1d9d06f-5292-402e-a886-9be1f0a48529

import Mathlib
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankAddOfBiprod
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDRAndDdRLeFilZeroOfTwist
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Theorems.hex_df.hex_67.Thm_GlobalTheory_Cmp_SmallJumps_filV_anti
import Theorems.hex_14.hex_f3.Thm_GlobalTheory_finite_jumps_inf_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockJumps
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount GlobalTheory.HTW.SumJumps GlobalTheory.Cmp.SmallJumps
open ReciprocityTheory.Gal (cycZ)
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace GlobalTheory.BlockJumps
theorem _root_.solution (ρ : Representation LL G V) (τ : K →ₐ[Qp] LL)
    (h : FiniteDimensional LL (DdRE PD ρ τ)) : ∃ J, IsJumpMultiset PD ρ τ J := by
  have hF : ∀ a, FilV PD (LL := LL) (V := V) (a + 1) ≤ FilV PD (LL := LL) (V := V) a :=
    fun a => filV_anti PD (by omega)
  have hfin := GlobalTheory.finite_jumps_inf_filtration LL _ _ _ h hF
  have h0 : ∀ a, 0 ≤ multV PD ρ τ a := fun a => by
    haveI : FiniteDimensional LL (FildR PD ρ τ a) :=
      Submodule.finiteDimensional_of_le (S₂ := DdRE PD ρ τ) inf_le_left
    have : finrank LL (FildR PD ρ τ (a + 1)) ≤ finrank LL (FildR PD ρ τ a) :=
      Submodule.finrank_mono (inf_le_inf_left _ (hF a))
    unfold multV
    omega
  have hs : (Function.support fun a => (multV PD ρ τ a).toNat).Finite := hfin.subset fun a ha he => by
    have he' : FildR PD ρ τ (a + 1) = FildR PD ρ τ a := he
    refine ha ?_
    change (multV PD ρ τ a).toNat = 0
    rw [multV, he', sub_self, Int.toNat_zero]
  refine ⟨Finsupp.toMultiset (Finsupp.ofSupportFinite _ hs), h, fun a => ?_⟩
  rw [Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe, Int.toNat_of_nonneg (h0 a)]
end GlobalTheory.BlockJumps
