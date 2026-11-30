-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.card_le_of_fibers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:54:33.559137+00:00
-- url     : https://prove2.me/submissions/b534e90f-141c-4689-885d-57dc2400c3fc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthOfInvariants
namespace GlobalTheory.CompanionTheory.GrowthOfInvariants
theorem _root_.solution {Q R E : Type} [AddCommGroup Q] [AddCommGroup E] [Finite R] [Finite E]
    (g : Q → R) (φ : E →+ Q) (hg : ∀ x y, g x = g y → ∃ e, x - y = φ e) :
    Nat.card Q ≤ Nat.card R * Nat.card E := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range]
  have h2 : Nat.card (Q ⧸ φ.range) ≤ Nat.card R := by
    refine Nat.card_le_card_of_injective (fun u => g u.out) ?_
    intro u v h
    obtain ⟨e, he⟩ := hg _ _ h
    rw [← QuotientAddGroup.out_eq' u, ← QuotientAddGroup.out_eq' v]
    refine (QuotientAddGroup.eq.mpr ?_).symm
    have : -v.out + u.out = φ e := by rw [← he]; abel
    rw [this]
    exact ⟨e, rfl⟩
  have h3 : Nat.card φ.range ≤ Nat.card E :=
    Nat.card_le_card_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  exact Nat.mul_le_mul h2 h3
end GlobalTheory.CompanionTheory.GrowthOfInvariants
