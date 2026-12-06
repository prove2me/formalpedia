-- Prove2me | solution 1 for GlobalTheory.MovedFrames.exists_upUni
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:19:34.126048+00:00
-- url     : https://prove2.me/submissions/cb41b33d-5e20-44e4-bf73-a4ef3cf8d942

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_e4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpperUnitriangularMul
import Definitions.hex_51.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovesToGivesIntegralMatrices
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_MovedFrames_exists_coef_of_mem_span_image
import Theorems.hex_4c.hex_af.Thm_GlobalTheory_MovedFrames_z_mem_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MovedFrames
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
theorem solution (F : LFlag S r T) (n : S.V ≃ₗ[E] S.V)
    (h1 : ∀ j, ∀ x ∈ Xflag F (j + 1), n x - x ∈ Xflag F j)
    (h2 : ∀ x ∈ orth S (Xsp F), n x - x ∈ Xsp F) :
    ∃ W : Matrix (Fin (r + 1)) (Fin (r + 1)) E, (∀ a b, b < a → W a b = 0) ∧ (∀ a, W a a = 1) ∧
      ∀ b, n (frame F b) = ∑ a, W a b • frame F a := by
  have key : ∀ b : Fin (r + 1), ∃ l : Fin r → E, (∀ k, b ≤ Fin.castSucc k → l k = 0) ∧
      n (frame F b) = frame F b + ∑ k, l k • F.fl.e k := by
    intro b
    induction b using Fin.lastCases with
    | last =>
      have hz : frame F (Fin.last r) = F.fl.z := by simp [frame, FlagG.fvec]
      have hm := h2 _ (z_mem_orth F.fl)
      have hm' : n F.fl.z - F.fl.z ∈ Submodule.span E (F.fl.e '' Set.univ) := by
        rw [Set.image_univ]; exact hm
      obtain ⟨l, -, hl⟩ := exists_coef_of_mem_span_image F.fl.e Set.univ hm'
      refine ⟨l, fun k hk => absurd hk (not_le.mpr (Fin.castSucc_lt_last k)), ?_⟩
      rw [hz, ← hl]; abel
    | cast i =>
      have hf : frame F (Fin.castSucc i) = F.fl.e i := by simp [frame, FlagG.fvec]
      have hmem : F.fl.e i ∈ Xflag F (i.val + 1) :=
        Submodule.subset_span (Set.mem_image_of_mem _ (show i ∈ {k : Fin r | k.1 < i.1 + 1} from Nat.lt_succ_self _))
      have hm : n (F.fl.e i) - F.fl.e i ∈ Submodule.span E (F.fl.e '' {k : Fin r | k.1 < i.1}) := by
        have := h1 i.val _ hmem
        rw [hf] at *
        exact this
      obtain ⟨l, hl0, hl⟩ := exists_coef_of_mem_span_image F.fl.e _ hm
      refine ⟨l, fun k hk => hl0 k ?_, ?_⟩
      · simp only [Set.mem_setOf_eq, not_lt]; exact Fin.castSucc_le_castSucc_iff.mp hk
      · rw [hf, ← hl]; abel
  choose l hl0 hl using key
  refine ⟨Matrix.of fun a b => Fin.snoc (α := fun _ => E) (l b) 0 a + if a = b then 1 else 0, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [Matrix.of_apply, if_neg (ne_of_gt hab), add_zero]
    induction a using Fin.lastCases with
    | last => simp
    | cast k => simp only [Fin.snoc_castSucc]; exact hl0 b k hab.le
  · intro a
    simp only [Matrix.of_apply, if_pos rfl]
    induction a using Fin.lastCases with
    | last => simp
    | cast k => simp only [Fin.snoc_castSucc]; rw [hl0 _ k le_rfl]; simp
  · intro b
    rw [hl b]
    simp only [Matrix.of_apply, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Fin.sum_univ_castSucc]
    simp [frame, FlagG.fvec, add_comm]
