-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.tTool2Z_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:09:12.622232+00:00
-- url     : https://prove2.me/submissions/9cb5fe74-a38f-49f8-8b09-683b69765e2e

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
import Theorems.hex_a0.hex_6f.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_serZ_exists
import Theorems.hex_49.hex_b2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_zb
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_zc
import Theorems.hex_c1.hex_97.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_zd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_fp_pull
import Theorems.hex_41.hex_85.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_rs_ex
import Theorems.hex_00.hex_89.Thm_Formalism_MainNotions_LiftingTheory_frame_p9A
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_33.hex_8d.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_satPCore_of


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
theorem _root_.solution [NeZero n] [IsDomain O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hinj : Function.Injective (algebraMap O LL))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.TTool2Z W := by
  intro hA hl j M X σ hc T hT i
  have hj : 1 ≤ j := by rcases hc with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> omega
  have hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W :=
    Formalism.MainNotions.UnusedSlot80.SatPW.satPCore_of W hinj (fun T hT => h9 T hT)
  have h2 := (hTr hA).2.1
  have h9r := (Formalism.MainNotions.LiftingTheory.frame_p9A W h9 hA T hT).1
  have hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W := Formalism.MainNotions.LiftingTheory.lifta_ring_of W h9r
  obtain ⟨r, s, hrs⟩ := rs_ex W hTr hlm h9r hA hl hc
  refine ⟨fun ζ hD h1 => ?_, fun ζ t hD h1 ht => zb W hR hsp hA h2 T hT i hj hD h1 ht,
    fun a a' ζ ζ' t t' t'' _ _ _ _ ht ht' ht'' =>
      fp_pull W T i j _ (zc W hinj hO2 h9 hH hR hsp hA h2 T hT i hj a a' ht ht' ht''),
    fun ζ t hD hM _ hXM ht => fp_pull W T i j _ (zd W hinj hO2 h9 hH hR hsp hA h2 T hT i hj hXM hD hM ht)⟩
  obtain ⟨c, hcs⟩ := serZ_exists W hinj hO2 h9 hH hA T hT i ζ hD h1
  exact ⟨_, c, r, s, hcs, hrs, rfl⟩
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
