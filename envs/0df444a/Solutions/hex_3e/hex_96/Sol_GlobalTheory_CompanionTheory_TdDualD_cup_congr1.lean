-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.cup_congr1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:59:45.2698+00:00
-- url     : https://prove2.me/submissions/86729bc7-3b92-4fd6-a3b3-92bc00f535b0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_CompanionTheory_TdDualD_liftD_mk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
namespace GlobalTheory.CompanionTheory.TdDualD
theorem _root_.solution {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
    (hP : ∀ x ∈ L.T, ∀ y ∈ L'.T, ∃ a : O, P x y = algebraMap O LL a) {ϖ : O} {r : ℕ}
    (d₁ d₂ : G → V) (e : G → V' ⧸ L'.T) (he : ∀ h, ϖ ^ r • e h = 0)
    (hd : ∀ g, ∃ t : ↥L.T, d₁ g - d₂ g = ϖ ^ r • (t : V)) (x : G × G) :
    ∃ a : O, cupLD L' P d₁ e x - cupLD L' P d₂ e x = algebraMap O LL a := by
  obtain ⟨t, ht⟩ := hd x.1
  have hw : ϖ ^ r • liftD L' (e x.2) ∈ L'.T := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, liftD_mk]
    exact he _
  obtain ⟨a, ha⟩ := hP t t.2 (ρ' x.1 (ϖ ^ r • liftD L' (e x.2))) (L'.stable _ _ hw)
  refine ⟨a, ?_⟩
  unfold cupLD
  rw [← LinearMap.sub_apply, ← map_sub, ht, ← ha, ← algebraMap_smul LL (ϖ ^ r) (t : V),
    ← algebraMap_smul LL (ϖ ^ r) (liftD L' (e x.2)), map_smul, map_smul, map_smul,
    LinearMap.smul_apply]
end GlobalTheory.CompanionTheory.TdDualD
