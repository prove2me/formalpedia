-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.phi_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:54:42.144293+00:00
-- url     : https://prove2.me/submissions/e4d39e62-145f-4b37-8819-e4bfe063e6a7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_c3.hex_69.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_smul_eq_zero_of_ne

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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
  (A : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ)
namespace GlobalTheory.CompanionTheory.GrowthOfInvariants
theorem _root_.solution [IsDomain O] [IsFractionRing O LL] {a : O} (ha : a ≠ 0)
    (hI : StableSub LA (Ideal.span {a} • ⊤ : Submodule O ↥LA.T)) :
    Function.Injective (phi A LA a hI) := by
  refine LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ ?_)
  intro m hm
  have h0 : (Submodule.Quotient.mk (m : ↥LA.T) :
      ↥LA.T ⧸ (Ideal.span {a} • ⊤ : Submodule O ↥LA.T)) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hm)
  obtain ⟨y, hy⟩ := mem_span_smul_top.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
  have hyf : y ∈ fixT A LA := by
    refine (mem_fixT A LA).mpr fun g => ?_
    have h1 := (mem_fixT A LA).mp m.2 g
    have h2 : ((m : ↥LA.T) : A.V) = a • (y : A.V) := congrArg Subtype.val hy
    rw [h2, (A.ρ g).map_smul_of_tower] at h1
    have h3 : a • (A.ρ g (y : A.V) - y) = 0 := by rw [smul_sub, h1, sub_self]
    exact sub_eq_zero.mp (smul_eq_zero_of_ne A ha h3)
  exact mem_span_smul_top.mpr ⟨⟨y, hyf⟩, Subtype.ext hy⟩
end GlobalTheory.CompanionTheory.GrowthOfInvariants
