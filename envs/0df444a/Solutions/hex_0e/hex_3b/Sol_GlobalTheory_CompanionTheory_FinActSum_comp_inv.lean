-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinActSum.comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:32:43.931488+00:00
-- url     : https://prove2.me/submissions/2ae070e0-1d19-4b04-8ee2-b860ea78cd7d

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_97.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSumFiberDecompositionStatement
import Definitions.hex_29.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictedProductQuotientStatement
import Definitions.hex_44.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSum
import Theorems.hex_e7.hex_8f.Thm_GlobalTheory_CompanionTheory_FinActSum_e_comm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActSum
variable {ι Γ : Type} [Group Γ] {Hl : ι → Type} [∀ i, Group (Hl i)]
namespace GlobalTheory.CompanionTheory.FinActSum
theorem _root_.solution {p : ∀ i, Γ →* Hl i} {e : ∀ i, Hl i →* Γ} {KH V : ∀ i, Subgroup (Hl i)} {f : ∀ i, Hl i → ℂ}
    (hpe : ∀ i m, p i (e i m) = m) (hpe' : ∀ i j m, i ≠ j → p j (e i m) = 1)
    (hsep : ∀ x y : Γ, (∀ i, p i x = p i y) → x = y) {g : Γ → ℂ}
    (hg : ∀ u, (∀ i, p i u ∈ V i) → ∀ x, g (x * u) = g x) {i : ι} {v : Hl i} (hv : v ∈ V i)
    (T : List ι) (hi : i ∉ T) (x : Γ) :
    comp e KH f g T (x * e i v) = comp e KH f g T x := by
  induction T generalizing x with
  | nil =>
    refine hg (e i v) (fun j => ?_) x
    by_cases hij : i = j
    · subst hij
      rw [hpe]
      exact hv
    · rw [hpe' i j v hij]
      exact one_mem _
  | cons j T ih =>
    have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    have hiT : i ∉ T := fun h => hi (List.mem_cons_of_mem _ h)
    change hint (KH j) (fun m => f j m * comp e KH f g T (x * e i v * e j m)) =
      hint (KH j) (fun m => f j m * comp e KH f g T (x * e j m))
    congr 1
    funext m
    rw [mul_assoc x, e_comm hpe hpe' hsep hij, ← mul_assoc, ih hiT]
end GlobalTheory.CompanionTheory.FinActSum
