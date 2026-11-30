-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.good_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:19.910944+00:00
-- url     : https://prove2.me/submissions/8a46e73a-624f-4f68-aa22-c6c25deba67c

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_0d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mapA_smul
import Theorems.hex_1f.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_map__pow_c5b715685b4b
import Theorems.hex_42.hex_00.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_map
import Theorems.hex_a9.hex_5f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution {T T' : LocLat G Qp LL O} (f : LatHom T.L T'.L) (hT : IsCrys PD T.ρ)
    (hT' : IsCrys PD T'.ρ) (c : ZMod n) (j y M σ : ℕ)
    {w τ : W.DD T} (h : Good W T c j y M σ w τ) : Good W T' c j y M σ (W.map f w) (W.map f τ) := by
  obtain ⟨κ, κ', S, hS, hX⟩ := h
  have hS' := solOK_map W f hT hT' c M hS
  rw [map_sub] at hS'
  refine ⟨κ, κ', W.map f S, ?_, ?_⟩
  · convert hS' using 2
    exact (W.map_γ f W.gam w).symm
  · have := inMultiple_map W f hT hT' c j _ hX
    convert this using 1
    rw [mapA_smul, map_sub, mapA_smul, mapA_smul, map_φpow]
end Formalism.MainNotions.UnusedSlot80.Relay2
