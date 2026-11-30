-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.PCutBoundGal.inI_of_mem_pi0_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:28:34.853665+00:00
-- url     : https://prove2.me/submissions/ba850ee8-51ab-46d8-b783-2afebedd4b7b

import Definitions.hex_7a.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsRhoZeroOfPi0
import Definitions.hex_b9.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InIOfMemPi0Lattice
import Theorems.hex_b6.hex_22.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_pi0_mem_ADelta
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
import Theorems.hex_85.hex_2b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__D_smulA_d71d56fe7302
import Theorems.hex_91.hex_c6.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_N__smul_83f6488757e4
import Theorems.hex_f0.hex_0f.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___N__9f0b578e4043
import Theorems.hex_12.hex_44.Thm_P2M_Formalism_MainNotions_N_Ln17_PCutBoundRep___smul_1c27679dadbd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.FrobeniusPowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17 Formalism.MainNotions.N.Ln17.PCutBoundGal
open Formalism.MainNotions.N.Ln17.PCutBoundRep Formalism.MainNotions.N.Ln17.PCutBoundRho
variable (W : LocWach PD LL O v n) {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.Ln17.PCutBoundGal
theorem _root_.solution (hT : IsCrys PD T.ρ) (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W)
    (hpi0 : ∃ u ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * u) {c : ZMod n} {z : W.DD T}
    (h : InFNc W T c W.π₀ z) : InI W T c z := by
  obtain ⟨y, hy, hyc, rfl⟩ := h
  obtain ⟨u, hu, hγπ⟩ := hpi0
  have hy' : y ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ y = y := hy
  refine ⟨?_, ?_, ?_⟩
  · show (letE (O := O) c : LetA O n) • (W.π₀ • y) = W.π₀ • y
    rw [smul_comm, hyc]
  · show ∀ δ ∈ W.DelF, W.γD T δ (W.π₀ • y) = W.π₀ • y
    intro δ hδ
    rw [GS.γD_smulA, TypesA.pi0_mem_ADelta W δ hδ, hy'.2 δ hδ]
  · refine ⟨u • W.γ T y - y, sub_mem (TypesA.NΔ_smul W hu (γ_NΔ W hT hP2 hy)) hy, ?_, ?_⟩
    · rw [smul_sub, hyc, smul_comm, ← GS.γA_letE W W.gam c, ← γ_smul, hyc]
    · rw [γ_smul, hγπ, smul_sub, mul_smul]
end Formalism.MainNotions.N.Ln17.PCutBoundGal
