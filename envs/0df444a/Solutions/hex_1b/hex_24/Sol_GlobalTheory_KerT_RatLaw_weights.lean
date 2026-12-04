-- Prove2me | solution 1 for GlobalTheory.KerT.RatLaw.weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:53.33761+00:00
-- url     : https://prove2.me/submissions/f4dd1d78-2071-40c9-9b82-489060ebc439

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmoothStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubstStatement
import Definitions.hex_04.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeCharProductFormulaNormOneStatement
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValuesStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Theorems.hex_d4.hex_98.Thm_GlobalTheory_KerT_RatLaw_even_rank
import Theorems.hex_29.hex_a4.Thm_Formalism_L2_Col_Wts_lamTrue_new
import Theorems.hex_9e.hex_50.Thm_GlobalTheory_GO_ChSrc_nuEnd_eq
import Theorems.hex_34.hex_29.Thm_GlobalTheory_GO_ChSrc_trueWt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.RatLaw
namespace GlobalTheory.KerT.RatLaw
theorem _root_.solution {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (u : Pr.Word) {i : ℕ} (hi : i < R.m) (τ : X.Tau)
    {z : ℤ} (hz : (W.hc u τ).e ⟨i, hi⟩ = z) :
    (nuLast W u i τ : ℤ) - (W.lamTrue u i τ).detShift = z - ((R.N (i + 1) / 2 : ℕ) : ℤ) ∧
      (W.lamTrue u (i + 1) τ).detShift = ((R.N i / 2 : ℕ) : ℤ) - z := by
  have half : ∀ k, (((R.N k / 2 : ℕ) : ℤ) : ℚ) = (R.N k : ℚ) / 2 := fun k => by
    obtain ⟨c, hc⟩ := even_rank R k
    have : R.N k / 2 = c := by omega
    rw [this, hc]
    push_cast
    ring
  constructor
  · have h1 := GlobalTheory.GO.ChSrc.nuEnd_cast (W.hc u) hi τ
    rw [GlobalTheory.GO.ChSrc.nuEnd_eq W u hi, GlobalTheory.GO.ChSrc.trueWt_eq, GlobalTheory.GO.ChSrc.sS, dif_pos hi] at h1
    have h2 := GlobalTheory.GO.ChSrc.zOf_spec R _ ((W.hc u τ).e_int ⟨i, hi⟩) (i + 1)
    rw [h1, add_sub_cancel_left]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sub, half, ← hz]
    exact h2
  · have hN : R.N i < R.N (i + 1) := by unfold Ranks.N; rw [add_mul]; omega
    have h1 := W.lamTrue_new u hi τ ⟨R.N (i + 1) - 1, by omega⟩ (by show ¬ R.N (i + 1) - 1 < R.N i; omega)
    apply Int.cast_injective (α := ℚ)
    rw [DomWeight.detShift, dif_pos (R.N_pos _), h1, Int.cast_sub, half, ← hz, sExp, Nat.add_sub_cancel, neg_sub]
end GlobalTheory.KerT.RatLaw
