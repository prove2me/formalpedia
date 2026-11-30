-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.XX_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:16:54.542139+00:00
-- url     : https://prove2.me/submissions/fa448418-72d1-4fd2-bbff-250044dec3b6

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
import Theorems.hex_3e.hex_96.Thm_GlobalTheory_CompanionTheory_TdDualD_cup_congr1
import Theorems.hex_fb.hex_e7.Thm_GlobalTheory_CompanionTheory_TdDualD_stp_act
import Theorems.hex_5d.hex_c4.Thm_GlobalTheory_CompanionTheory_TdDualD_lq_stp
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
theorem _root_.solution {Cob : (G × G → LL) → Prop}
    (hCob : ∀ z z' : G × G → LL, (∀ x, ∃ a : O, z x - z' x = algebraMap O LL a) → (Cob z ↔ Cob z'))
    {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
    (hP : ∀ x ∈ L.T, ∀ y ∈ L'.T, ∃ a : O, P x y = algebraMap O LL a) {ϖ : O} (r : ℕ)
    {S : Submodule O (G → V' ⧸ L'.T)} {c : G → V' ⧸ L'.T} (hck : ∀ h, ϖ ^ r • c h = 0)
    {d : G → ↥L.T ⧸ Ip L ϖ (r + 1)} (hd : d ∈ XX Cob L L' P ϖ S c (r + 1)) :
    (fun g => stp L ϖ r (d g)) ∈ XX Cob L L' P ϖ S c r := by
  have hlift : ∀ g, ∃ t : ↥L.T, (fun g => (lq L _ (stp L ϖ r (d g)) : V)) g -
      (fun g => (lq L _ (d g) : V)) g = ϖ ^ r • (t : V) := fun g => lq_stp L ϖ r (d g)
  refine ⟨⟨hd.1.1.comp _, fun g h => ?_⟩, fun s hs hk => ?_, fun hc => hd.2.2 ?_⟩
  · change stp L ϖ r (d (g * h)) = _
    rw [hd.1.2 g h, map_add, stp_act]
  · refine (hCob _ _ (cup_congr1 hP _ _ s hk hlift)).2 (hd.2.1 s hs fun h => ?_)
    rw [pow_succ', mul_smul, hk, smul_zero]
  · exact (hCob _ _ (cup_congr1 hP _ _ c hck hlift)).1 hc
end GlobalTheory.CompanionTheory.TdDualD
