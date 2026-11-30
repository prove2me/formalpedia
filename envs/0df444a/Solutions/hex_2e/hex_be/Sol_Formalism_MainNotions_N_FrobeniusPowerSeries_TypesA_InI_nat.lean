-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA.InI_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:45:07.183373+00:00
-- url     : https://prove2.me/submissions/6506a16e-7fc1-4c4d-8eed-0ec568db87b9

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Theorems.hex_f6.hex_70.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_natA_smul
import Theorems.hex_96.hex_b5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_InFNc_smul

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
theorem _root_.solution {c : ZMod n} (N : ℕ) {w : W.DD T} (h : InI W T c w) :
    InI W T c (((N : ℕ) : LetA O n) • w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1 : (letE (O := O) c : LetA O n) • w = w := h1
  have h2 : ∀ δ ∈ W.DelF, W.γD T δ w = w := h2
  refine ⟨?_, ?_, ?_⟩
  · show (letE (O := O) c : LetA O n) • (((N : ℕ) : LetA O n) • w) = ((N : ℕ) : LetA O n) • w
    rw [smul_comm, h1]
  · show ∀ δ ∈ W.DelF, W.γD T δ (((N : ℕ) : LetA O n) • w) = ((N : ℕ) : LetA O n) • w
    intro δ hδ; rw [natA_smul, map_nsmul, h2 δ hδ]
  · have : W.γ T (((N : ℕ) : LetA O n) • w) - ((N : ℕ) : LetA O n) • w =
        ((N : ℕ) : LetA O n) • (W.γ T w - w) := by
      rw [natA_smul, natA_smul, map_nsmul, smul_sub]
    rw [this]; exact InFNc_smul W (natCast_mem _ _) h3
end Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
