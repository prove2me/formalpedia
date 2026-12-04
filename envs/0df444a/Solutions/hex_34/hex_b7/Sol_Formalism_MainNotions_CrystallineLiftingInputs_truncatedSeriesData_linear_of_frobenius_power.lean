-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.linear_of_frobenius_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:36:57.237563+00:00
-- url     : https://prove2.me/submissions/d3231c33-6bf6-48d1-a547-c33607f7d68c

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_bb.hex_de.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_ser_unique
import Theorems.hex_bb.hex_48.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF
import Theorems.hex_d2.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_sat
import Theorems.hex_9a.hex_f7.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_red
import Theorems.hex_18.hex_aa.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_sub
import Theorems.hex_5c.hex_bb.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_add
import Theorems.hex_66.hex_a6.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_smul
import Theorems.hex_89.hex_86.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_osmul
import Theorems.hex_c2.hex_62.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_sum
import Theorems.hex_dc.hex_3c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_let_fix
import Theorems.hex_80.hex_cf.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_truncatedSeries_pow_shift
import Theorems.hex_21.hex_4c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_truncatedSeries_sub
import Theorems.hex_4b.hex_6e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_S_mem
import Theorems.hex_fe.hex_d7.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_ser_lin
import Theorems.hex_8a.hex_34.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_truncatedSeries_linear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFP_osmul
import Theorems.hex_41.hex_ec.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_osmul
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_3c.hex_18.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_neg
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [NeZero n] [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) {j M X σ : ℕ} (hj : 1 ≤ j) (a a' : O)
    {w w' z z' z'' : W.DD T} (hz : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T i j M X σ w z)
    (hz' : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T i j M X σ w' z')
    (hz'' : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T i j M X σ (a • w + a' • w') z'') :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T i j (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) (z'' - (a • z + a' • z')) := by
  obtain ⟨c, r, s, hc, hrs, hzd⟩ := hz
  obtain ⟨c', r', s', hc', hrs', hzd'⟩ := hz'
  obtain ⟨c'', r'', s'', hc'', hrs'', hzd''⟩ := hz''
  set K0 := max M X + 1
  have hc3 := ser_lin W T i a a' hc hc'
  obtain ⟨t, b, hb, hbΔ, hbe⟩ := ser_unique W hinj hO2 h9 hH hA T hT i _ c'' _ hc'' hc3 K0
  obtain ⟨Gv, hGv, hred⟩ := red W hR T i hc hrs hzd t
  obtain ⟨Gv', hGv', hred'⟩ := red W hR T i hc' hrs' hzd' t
  obtain ⟨Gv'', hGv'', hred''⟩ := red W hR T i hc'' hrs'' hzd'' t
  rw [truncatedSeries_pow_shift] at hred hred' hred''
  have hl : ∀ y, (letE i : LetA O n) • (c'' y - (a • c y + a' • c' y)) = c'' y - (a • c y + a' • c' y) :=
    fun y => L_sub W (hc''.2.1 y).1.1 (L_add W (L_osmul W _ (hc.2.1 y).1.1) (L_osmul W _ (hc'.2.1 y).1.1))
  obtain ⟨hb', hvb⟩ := let_fix W T i K0 hb hbΔ
    (L_osmul W _ (L_sum W _ _ fun y _ => L_osmul W _ (L_smul W _ (hl y)))) hbe
  have hD : z'' - (a • z + a' • z') ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j := by
    have e : z'' - (a • z + a' • z') =
        a • ∑ y ∈ Finset.range K0, s y • ((W.φD T) ^ j) (c y) +
          a' • ∑ y ∈ Finset.range K0, s' y • ((W.φD T) ^ j) (c' y) -
          ∑ y ∈ Finset.range K0, s'' y • ((W.φD T) ^ j) (c'' y) := by
      rw [hzd'', hzd, hzd', map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
        smul_add, smul_sub, smul_sub, smul_comm _ a, smul_comm _ a']
      abel
    rw [e]
    exact (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sub_mem ((Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).add_mem
      (Pp_osmul W T i j a _ (S_mem W hR T i hc hrs)) (Pp_osmul W T i j a' _ (S_mem W hR T i hc' hrs')))
      (S_mem W hR T i hc'' hrs'')
  refine sat W hsp hA T hT i j M X hD (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t) ?_
  have hE : ((PD.p : ℕ) : O) ^ t • E0 W T K0 (a • w + a' • w') c'' =
      a • (((PD.p : ℕ) : O) ^ t • E0 W T K0 w c) + a' • (((PD.p : ℕ) : O) ^ t • E0 W T K0 w' c') -
        W.π₀ ^ K0 • ((letE i : LetA O n) • b) := by
    have hs := truncatedSeries_sub W T K0 (a • w + a' • w') c'' (fun y => a • c y + a' • c' y)
    rw [truncatedSeries_linear, sub_eq_iff_eq_add] at hs
    rw [hs, ← hvb, smul_add, smul_add, smul_neg, smul_comm _ a, smul_comm _ a']
    abel
  have e : ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t) • (z'' - (a • z + a' • z')) =
      -(((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (W.π₀ ^ K0 • ((letE i : LetA O n) • b))) +
        Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • (Gv'' - (a • Gv + a' • Gv')) := by
    have hsm : ∀ (o : O) (Y : W.DD T), o • (((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) Y) =
        ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (o • Y) := fun o Y => by
      rw [LinearMap.map_smul_of_tower, smul_comm]
    rw [smul_sub, smul_add, smul_comm _ a z, smul_comm _ a' z', hred, hred', hred'', hE, smul_add a,
      smul_add a', hsm a, hsm a', smul_comm a (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) Gv,
      smul_comm a' (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) Gv', map_sub, map_add, smul_sub, smul_add, smul_sub, smul_add]
    abel
  rw [e]
  exact inMultiple_add W T i j _ (inMultiple_neg W T i j _ (InFP_osmul W T i j _ _ (keyF W hR.πΔ h2 T i hj M X hb')))
    (inMultiple_of_mem W T i j _ ((Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sub_mem hGv'' ((Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).add_mem
      (Pp_osmul W T i j a _ hGv) (Pp_osmul W T i j a' _ hGv'))))
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
