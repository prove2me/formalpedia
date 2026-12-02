-- Prove2me | solution 1 for GlobalTheory.HeightsClauseCompare.partB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:23:53.700301+00:00
-- url     : https://prove2.me/submissions/2fce7515-8da7-4930-88e9-a108248f8b9d

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a8.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LocalRingStructure
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LetterSandwichOfFrobMatrices
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CriterionWithoutRoot
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_HeightsClauseCompare_memLoc_iff
import Theorems.hex_fb.hex_95.Thm_GlobalTheory_HeightsClauseCompare_fixed_of_memInv
import Theorems.hex_fa.hex_a0.Thm_GlobalTheory_HeightsClauseCompare_van_other
import Theorems.hex_bd.hex_27.Thm_GlobalTheory_HeightsClauseCompare_van_letE_iff
import Theorems.hex_81.hex_9a.Thm_GlobalTheory_HeightsClauseCompare_mem_N_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_WachHeightTest_qRoot_iff
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_WachLettersCompare_Q_pow_smul_cancel
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_WachLettersCompare_letE_mul_self
import Theorems.hex_36.hex_07.Thm_GlobalTheory_WachLettersCompare_letE_smul_mem
import Theorems.hex_04.hex_52.Thm_GlobalTheory_WachLettersCompare_mem_Nl_iff
import Theorems.hex_07.hex_72.Thm_GlobalTheory_WachLettersCompare_neZero_letters
import Theorems.hex_ba.hex_3e.Thm_P2M_GlobalTheory_WachLettersCompare__D_smulA_1d6e3a28cb08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightsClauseCompare
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.LocalRingStructure
open GlobalTheory.WachLettersCompare (mem_Nl_iff letE_smul_mem φD_smulA neZero_letters Q_pow_smul_cancel
  letE_mul_self)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.HeightsClauseCompare
theorem _root_.solution {ι : Type} [Fintype ι] (nb : Module.Basis ι (LetA O n) ↥(W.N T))
    (hO : ∀ ζ : LL, IsPrimitiveRoot ζ (PD.p ^ W.s) → ∃ c : O, algebraMap O LL c = ζ) :
    PartB W T ↔ ∀ x : W.DD T, (∃ k : ℕ, W.Q ^ k • x ∈ W.N T) →
      (x ∈ W.N T ↔ ∀ i ζ, QRoot W i ζ → ∀ k : ℕ, W.Q ^ k • x ∈ W.N T →
        W.Q ^ k • x ∈ vanI W i ζ k • W.N T) := by
  have hr : ∀ i ζ, QRoot W i ζ ↔ IsPrimitiveRoot ζ (PD.p ^ W.s) := fun i ζ =>
    (GlobalTheory.WachHeightTest.qRoot_iff W i ζ).trans ⟨fun h => h.2, fun h => ⟨hO ζ h, h⟩⟩
  constructor
  · intro H x hx
    have hi : ∀ i, MemInv W T i ((letE i : LetA O n) • x) := fun i => by
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, by rw [smul_comm]; exact letE_smul_mem W T i hk⟩
    rw [mem_N_iff W T x]
    refine forall_congr' fun i => ?_
    rw [H i _ (hi i)]
    refine forall_congr' fun ζ => ?_
    rw [← hr i ζ]
    refine imp_congr_right fun hζ => ?_
    rw [memLoc_iff W T nb hζ (hi i), van_letE_iff W T nb hζ hx]
    rfl
  · intro H i y hy
    have he := fixed_of_memInv W T hy
    have hx : ∃ k : ℕ, W.Q ^ k • y ∈ W.N T := by
      obtain ⟨k, hk⟩ := hy
      exact ⟨k, ((mem_Nl_iff W T i _).1 hk).1⟩
    rw [mem_Nl_iff, and_iff_left he, H y hx]
    constructor
    · intro h ζ hζ
      exact (memLoc_iff W T nb ((hr i ζ).2 hζ) hy).2 (h i ζ ((hr i ζ).2 hζ))
    · intro h i' ζ hζ
      by_cases hi : i' = i
      · subst hi
        exact (memLoc_iff W T nb hζ hy).1 (h ζ ((hr _ ζ).1 hζ))
      · exact van_other W T hi ζ he
end GlobalTheory.HeightsClauseCompare
