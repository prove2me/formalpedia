-- Prove2me | solution 1 for GlobalTheory.TateLevel.level_pairing_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:01.124766+00:00
-- url     : https://prove2.me/submissions/4931cd75-9227-4961-9776-9b197e7f1beb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatum
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Definitions.hex_b7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeLevelPrimePow
import Theorems.hex_ab.hex_c1.Thm_GlobalTheory_TateLevel_exists_level_pairing
import Theorems.hex_5e.hex_7e.Thm_GlobalTheory_TateLevel_cobO_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateLevel
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.TateLevel
theorem _root_.solution [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O LL]
    (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {m : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' m)
    (I : Submodule O ↥LA.T) (I' : Submodule O ↥LA'.T) (s : LL)
    (hsI : ∀ t ∈ I, ∀ y ∈ LA'.T, s * m (t : A.V) y ∈ L1.T)
    (hsI' : ∀ x ∈ LA.T, ∀ t ∈ I', s * m x (t : A'.V) ∈ L1.T)
    (hI : StableSub LA I) (hI' : StableSub LA' I')
    (hlc' : ∀ y, IsLocallyConstant fun g => actQ LA' I' hI' g y)
    {S : Submodule O LL}
    (e : ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T)) ≃ₗ[O] (LL ⧸ S))
    (nondeg : ∀ c ∈ quotientCocycles LA I hI, (∀ c' ∈ quotientCocycles LA' I' hI', CobO PD L1 (fun x => s *
        m (Formalism.MainNotions.LocalSituation.liftQ LA I (c x.1)) (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' I' (c' x.2))))) →
        c ∈ BQ LA I hI) :
    ∃ β : QuotientCohomology LA' I' hI' →ₗ[O] QuotientCohomology LA I hI →ₗ[O] (LL ⧸ S),
      (∀ c, (∀ y, β y c = 0) → c = 0) ∧
      ∀ (d : ↥(latticeCocycles LA)) (h : redT LA I d ∈ quotientCocycles LA I hI) (c' : ↥(quotientCocycles LA' I' hI')),
        β (Submodule.Quotient.mk c') (Submodule.Quotient.mk ⟨redT LA I d, h⟩) = 0 →
        CobO PD L1 (cupLD LA' m (d : G → A.V) (fun g => (Submodule.Quotient.mk
          (s • Formalism.MainNotions.LocalSituation.liftQ LA' I' ((c' : G → ↥LA'.T ⧸ I') g)) : A'.V ⧸ LA'.T))) := by
  refine (exists_level_pairing m L1 I I' s hsI hsI' hI hI' hd.1.1 hlc' e).elim fun β hβ => ?_
  refine ⟨β, fun c hc => ?_, fun d h c' hb => ?_⟩
  · refine (Submodule.Quotient.mk_surjective _ c).elim fun c₀ hc₀ => ?_
    subst hc₀
    exact (Submodule.Quotient.mk_eq_zero _).2
      (nondeg c₀.1 c₀.2 fun c' hc' => (hβ c₀ ⟨c', hc'⟩).1 (hc _))
  · exact cobO_red L1 hL1 hd I I' s hsI d c'.1 ((hβ ⟨_, h⟩ c').1 hb)
end GlobalTheory.TateLevel
