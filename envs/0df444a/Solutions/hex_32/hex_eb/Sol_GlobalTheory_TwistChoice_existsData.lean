-- Prove2me | solution 1 for GlobalTheory.TwistChoice.existsData
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:18.572705+00:00
-- url     : https://prove2.me/submissions/48af3b50-0a7f-4ee5-8b3b-be5da27cf249

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_1b.hex_02.Thm_Formalism_MainNotions_twEps_pos
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_TwistChoice_ReadsAt_inW1
import Theorems.hex_7b.hex_ff.Thm_GlobalTheory_TwistChoice_ReadsAt_overOnePair
import Theorems.hex_f0.hex_c1.Thm_GlobalTheory_TwistChoice_exists_apart_choice
import Theorems.hex_c5.hex_52.Thm_GlobalTheory_TwistChoice_exists_finset_apart
import Theorems.hex_b4.hex_68.Thm_GlobalTheory_TwistChoice_exists_inputs
import Theorems.hex_ce.hex_6d.Thm_GlobalTheory_TwistChoice_exists_readsAt_of_pair
import Theorems.hex_9a.hex_da.Thm_GlobalTheory_TwistChoice_exists_settings
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_TwistChoice_goodTw_union
import Theorems.hex_32.hex_85.Thm_GlobalTheory_TwistChoice_overOnePair_conj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
theorem solution (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) E N0) (hS : TwistedPairSettingHyps D)
    (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) (hc : TwCoverPair D) (hG : IsGalois ℚ ↥D.LL0) : ExistsData D E N0 := by
  classical
  obtain ⟨S, hI⟩ := exists_inputs E N0 hR hT
  refine ⟨S, fun A => ?_⟩
  rcases isEmpty_or_nonempty (TwPl D) with he | ⟨⟨w₀⟩⟩
  · exact ⟨he.elim, fun _ => true, he.elim, he.elim, he.elim, fun _ => he.elim⟩
  obtain ⟨i₀, -⟩ := exists_readsAt_of_pair hc w₀.2
  obtain ⟨twI, sd, h1, h2⟩ := exists_settings hG hc i₀
  let T : Finset D.ntw.Tw := if h : {w | TwistedAt D w}.Finite then h.toFinset.image twI else ∅
  obtain ⟨f, hf, hf'⟩ := exists_apart_choice (D := D)
    (Z := fun i => Σ (Q : Finset (PlE D.host)) (k : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ) (fun _ z => z.1)
    (fun i z => D.ntw.NonzeroIndexPlace i → GoodPack ⟨E, N0, S⟩ ⟨i, z⟩ ∧ Disjoint z.1 (A i)) (fun i B => by
      by_cases hi : D.ntw.NonzeroIndexPlace i
      · obtain ⟨B', hB'⟩ := exists_finset_apart B
        obtain ⟨Q, k, ψ, h⟩ := hconds i hi (hS i hi) _ (twEps_pos D i) (hI i hi).1 _ (hI i hi).2 (AvRec D ∪ (A i ∪ B'))
        obtain ⟨h3, h4⟩ := goodTw_union h
        rw [Finset.disjoint_union_right] at h4
        exact ⟨⟨Q, k, ψ⟩, fun _ => ⟨⟨hI i hi, h3⟩, h4.1⟩, hB' Q h4.2⟩
      · exact ⟨⟨∅, 0, 1⟩, fun h => absurd h hi, fun P hP => by simp at hP⟩) T
  have h3 : ∀ w w' : TwPl D, OverOnePair D w.1 w'.1 →
      (⟨twI w'.1, f (twI w'.1)⟩ : TwPack D) = ⟨twI w.1, f (twI w.1)⟩ := fun w w' h =>
    congrArg (fun i => (⟨i, f i⟩ : TwPack D)) (h2 _ _ h)
  have h4 := fun w : TwPl D => hf _ ((h1 w.1 w.2).1.inW1 hG w.2)
  refine ⟨fun w => ⟨twI w.1, f (twI w.1)⟩, sd,
    fun w => ⟨(h1 w.1 w.2).1, h3 w w.conj (overOnePair_conj w.1), (h1 w.1 w.2).2, (h4 w).1⟩, fun w => (h4 w).2, h3,
    fun hfin w w' hne => ?_⟩
  have hT' : ∀ v : TwPl D, twI v.1 ∈ T := fun v => by
    simp only [T, dif_pos hfin]
    exact Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 v.2)
  refine hf' _ (hT' w) _ (hT' w') fun heq => hne ?_
  exact (h1 w.1 w.2).1.overOnePair hG (heq ▸ (h1 w'.1 w'.2).1)
