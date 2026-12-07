-- Prove2me | solution 1 for GlobalTheory.NLinkTyp.starH_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:11:22.330781+00:00
-- url     : https://prove2.me/submissions/ea6458d6-6436-44f4-b62a-81cd97fbfbfa

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParamsStatement
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_d6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_SemisimpleDecompositionOf
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_41.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarBoundOfMultiplicity
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_d9.hex_02.Thm_Formalism_MainNotions_TwistedPlaces_TwPl_twLoc
import Theorems.hex_71.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_admissibleMeanCondition_holds
import Theorems.hex_ac.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_mem_twAt
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_blockJumps_at_mult


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLinkTyp
open Classical
namespace GlobalTheory.NLinkTyp
theorem _root_.solution {D : D7} (L : SizeData₂ D) (C : ℝ)
    (hloc : ∀ i : D.nd.Loc, TwistedPlaces.TwLoc D i → D.nd.l i ∈ TwistedPlaces.gset D →
      (D.nd.etaLoc i : ℝ) ≤ ∑ π ∈ D.nd.Zgood i, (D.nd.mult i π : ℝ) *
        (C * L.sc.x ^ C * L.etaSz + TwistedPlaces.epsL (D.nd.l i) + TwistedPlaces.VVr D (D.nd.l i) + TwistedPlaces.vhE D (D.nd.l i) +
          TwistedPlaces.epsL (D.nd.l i)))
    (hM : ∀ l ∈ TwistedPlaces.gset D,
      0 ≤ C * L.sc.x ^ C * L.etaSz + TwistedPlaces.epsL l + TwistedPlaces.VVr D l + TwistedPlaces.vhE D l + TwistedPlaces.epsL l)
    (hmult : MultLe L) (h3 : TwistedPlaces.adm3 L) : StarH L C := by
  intro j hj l hl
  set M := C * L.sc.x ^ C * L.etaSz + TwistedPlaces.epsL l + TwistedPlaces.VVr D l + TwistedPlaces.vhE D l + TwistedPlaces.epsL l with hMdef
  have hM0 : 0 ≤ M := hM l hl
  have hlp : l.Prime := by
    unfold TwistedPlaces.gset at hl
    rcases Finset.mem_insert.1 hl with h | h
    · rw [h]; exact D.host.g_prime 0
    · rw [Finset.mem_singleton.1 h]; exact D.host.g_prime 1
  have hj' : 1 ≤ j ∧ j ≤ D.R.m := Finset.mem_Icc.1 hj
  have hw : ∀ w ∈ TwistedPlaces.twAt L l, (D.what₂.etaJ j w : ℝ) ≤ (L.dZ0 j : ℝ) * M := by
    intro w hw
    obtain ⟨_, htw, hres⟩ := TwistedPlaces.mem_twAt.1 hw
    rw [D.etaJ_tie j w hj'.1 hj'.2]
    push_cast
    calc ∑ i ∈ D.nd.locs j w, (D.nd.etaLoc i : ℝ)
        ≤ ∑ i ∈ D.nd.locs j w, ∑ π ∈ D.nd.Zgood i, (D.nd.mult i π : ℝ) * M := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hli : D.nd.l i = l := by
            rw [← D.nd.w_l i, ((D.nd.locs_mem j w i).1 hi).2, hres]
          have := hloc i (htw.twLoc hi) (hli ▸ hl)
          rw [hli] at this
          exact this
      _ = (∑ i ∈ D.nd.locs j w, ∑ π ∈ D.nd.Zgood i, (D.nd.mult i π : ℝ)) * M := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ ≤ (L.zeroSpaceRankAtPlace j w : ℝ) * M := mul_le_mul_of_nonneg_right (hmult j hj w htw) hM0
      _ = (L.dZ0 j : ℝ) * M := by rw [h3 j hj w htw]
  unfold TwistedPlaces.etaAt
  have hnn : ∀ w, 0 ≤ SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) := fun w =>
    mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  calc ∑ w ∈ TwistedPlaces.twAt L l, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * (D.what₂.etaJ j w : ℝ)
      ≤ ∑ w ∈ TwistedPlaces.twAt L l, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * ((L.dZ0 j : ℝ) * M) :=
        Finset.sum_le_sum fun w h => mul_le_mul_of_nonneg_left (hw w h) (hnn w)
    _ = (∑ w ∈ TwistedPlaces.twAt L l, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ)) * ((L.dZ0 j : ℝ) * M) := by
        rw [Finset.sum_mul]
    _ ≤ Real.log l * ((L.dZ0 j : ℝ) * M) :=
        mul_le_mul_of_nonneg_right (TwistedPlaces.admissibleMeanCondition_holds L l hlp) (mul_nonneg (Nat.cast_nonneg _) hM0)
    _ = Real.log l * (L.dZ0 j : ℝ) * M := by ring
end GlobalTheory.NLinkTyp
