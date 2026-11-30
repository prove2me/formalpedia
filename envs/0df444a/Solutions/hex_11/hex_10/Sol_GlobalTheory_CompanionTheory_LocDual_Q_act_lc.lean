-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Q.act_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:42:16.897529+00:00
-- url     : https://prove2.me/submissions/67fd951a-84e0-450f-acf5-42fb1c9e1338

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Theorems.hex_af.hex_04.Thm_GlobalTheory_CompanionTheory_LocDual_Q_mem_smul_top
import Theorems.hex_5b.hex_a4.Thm_GlobalTheory_CompanionTheory_LocDual_Q_actQ_mk
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_TateTop_IsCoc_add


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q
namespace GlobalTheory.CompanionTheory.LocDual.Q
theorem _root_.solution {G Qp LL O : Type} [Group G] [TopologicalSpace G] [Field Qp] [Field LL] [Algebra Qp LL] [CommRing O]
    [Algebra O LL] [TopologicalSpace LL] (A : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ) (ϖ : O) (r : ℕ)
    (hI : StableSub LA (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T))
    (hB : (nhds (0 : A.V)).HasBasis (fun _ : ℕ => True) (fun n => (fun x => ϖ ^ n • x) '' (LA.T : Set A.V)))
    (m : ↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T)) :
    IsLocallyConstant fun g => actQ LA _ hI g m := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g0
  have hU := hB.mem_of_mem (i := r) trivial
  have hc : Filter.Tendsto (fun g => A.ρ g (x : A.V) + (-(A.ρ g0 (x : A.V)))) (nhds g0) (nhds 0) := by
    have h1 : Filter.Tendsto (fun g => A.ρ g (x : A.V) + (-(A.ρ g0 (x : A.V)))) (nhds g0)
        (nhds (A.ρ g0 (x : A.V) + (-(A.ρ g0 (x : A.V))))) :=
      ((A.cont (x : A.V)).add continuous_const).tendsto g0
    rwa [add_neg_cancel] at h1
  filter_upwards [hc hU] with g hg
  obtain ⟨t, ht, he⟩ := hg
  rw [actQ_mk, actQ_mk]
  refine (Submodule.Quotient.eq _).2 ((mem_smul_top _ _).2 ⟨⟨t, ht⟩, Subtype.ext ?_⟩)
  change A.ρ g (x : A.V) - A.ρ g0 (x : A.V) = ϖ ^ r • t
  rw [sub_eq_add_neg]
  exact he.symm
end GlobalTheory.CompanionTheory.LocDual.Q
