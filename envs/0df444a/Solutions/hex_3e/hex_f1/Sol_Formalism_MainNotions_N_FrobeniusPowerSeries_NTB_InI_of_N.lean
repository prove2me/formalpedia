-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NTB.InI_of_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:40.364883+00:00
-- url     : https://prove2.me/submissions/2a0829de-4656-4b90-8eb0-8ba281a72398

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_89.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__A_letE_ac3cad67f4b3
import Theorems.hex_a3.hex_70.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__D_smulA_0f1d6466d1e9
import Theorems.hex_3c.hex_42.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_smul_mem_N__7ff2c58a42ef
import Theorems.hex_fb.hex_92.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_letE_idem
import Theorems.hex_64.hex_c3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_letE_mem
import Theorems.hex_cd.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_p9mod_of
import Theorems.hex_d0.hex_e8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD_letE_idem
import Theorems.hex_f3.hex_b7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD_letE_mem
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
import Theorems.hex_85.hex_2b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__D_smulA_d71d56fe7302
import Theorems.hex_96.hex_44.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_smul_mem_N__7abbbfbe613b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) {T : LocLat G Qp LL O}
    (hT : IsCrys PD T.ρ) (c : ZMod n) {x : W.DD T} (hx : x ∈ W.NΔ T)
    (hxc : (letE (O := O) c : LetA O n) • x = x) : InI W T c x := by
  obtain ⟨-, -, hγ⟩ := p9mod_of W hcase hP9 T hT
  obtain ⟨x', hx', hxx'⟩ := hγ x hx
  have hγc : W.γ T ((letE (O := O) c : LetA O n) • x) = (letE (O := O) c : LetA O n) • W.γ T x := by
    show W.γD T W.gam _ = _
    rw [γD_smulA, γA_letE]
    rfl
  refine ⟨hxc, hx.2, (letE (O := O) c : LetA O n) • x', smul_mem_NΔ W T (letE_mem W c) hx', ?_, ?_⟩
  · rw [smul_smul, letE_idem]
  · rw [smul_comm, ← hxx', smul_sub, ← hγc, hxc]
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
