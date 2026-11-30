-- Prove2me | solution 1 for GlobalTheory.Pass.LocDirect.finrank_H1fT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:13:19.678435+00:00
-- url     : https://prove2.me/submissions/f3c83041-0cfd-41e7-9244-7e69198b79cd

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_31.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTmulOne
import Definitions.hex_87.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsUEqCycLL
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_13.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousDualMat
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeRankBound
import Theorems.hex_3f.hex_d8.Thm_GlobalTheory_BlochKatoRank_rank_subquotient_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDirect
namespace GlobalTheory.Pass.LocDirect
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [IsDomain O] [Algebra O LL] [IsFractionRing O LL] (A : GRep G Qp LL O) (L : Lattice (O := O) A.ρ), (∀ y : G → A.V, Continuous y → ∃ m : O, m ≠ 0 ∧ ∀ g, m • y g ∈ L.T) → finrank O ↥(latticeFiniteCohomology PD L) = finrank LL (FiniteCohomology PD A.ρ) := by
  intro G _ _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ PD LL O _ _ _ _ _ _ _ A L hT
  have h := GlobalTheory.BlochKatoRank.rank_subquotient_eq (O := O) (K := LL) (X := G → A.V) (Y := G → A.V)
    LinearMap.id (latticeCocycles L) (latticeCoboundaries L) (latticeFiniteCocycles PD L) (finiteCocycles PD A.ρ) (Formalism.WeaklyAdmissibleFiltrations.B1 A.ρ)
    (fun a ha => ha.2) ?_ ?_ ?_
  · exact congrArg Cardinal.toNat h
  · rintro b ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · rintro a ⟨x, rfl⟩
    obtain ⟨m, hm, hx⟩ := hT (fun _ => x) continuous_const
    refine ⟨m, hm, m • x, hx Classical.ofNonempty, ?_⟩
    change cob A.ρ (m • x) = m • cob A.ρ x
    exact LinearMap.map_smul_of_tower _ _ _
  · intro y hy
    obtain ⟨m, hm, hy'⟩ := hT y hy.1.1
    have hZ : m • y ∈ latticeCocycles L :=
      ⟨(continuousCocycles A.ρ).smul_of_tower_mem m hy.1, Submodule.mem_pi.2 fun g _ => hy' g⟩
    exact ⟨m, hm, m • y, hZ, ⟨hZ, (finiteCocycles PD A.ρ).smul_of_tower_mem m hy⟩, rfl⟩
end GlobalTheory.Pass.LocDirect
