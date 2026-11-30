-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA.InFNc_one_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:17:15.435905+00:00
-- url     : https://prove2.me/submissions/845076e2-5d07-409c-86a6-31cfa1881c38

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Theorems.hex_91.hex_c6.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_N__smul_83f6488757e4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
variable (W : LocWach PD LL O v n)
variable {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
theorem _root_.solution {c : ZMod n} {f : LetA O n} {x : W.DD T} (hf : f ∈ W.AΔ) (h : InFNc W T c f x) :
    InFNc W T c 1 x := by
  obtain ⟨y, hy, hyc, rfl⟩ := h
  exact ⟨f • y, NΔ_smul W hf hy, by rw [smul_smul, mul_comm, ← smul_smul, hyc], (one_smul _ _).symm⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
