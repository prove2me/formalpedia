-- Prove2me | Definitions.hex_44.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:08:29.526611+00:00
-- url     : https://prove2.me/theorems/4472c38e-8e66-583e-a56d-4e8745c7b7ab
-- title:
--   Restricted Product Hecke Sum
-- statement:
--   Definitions and structural lemmas for Restricted Product Hecke Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHeckeSum.lean

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_97.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSumFiberDecompositionStatement
import Definitions.hex_29.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictedProductQuotientStatement
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
namespace GlobalTheory.CompanionTheory.FinActSum
variable {ι Γ : Type} [Group Γ] {Hl : ι → Type} [∀ i, Group (Hl i)]
def fac (V : ∀ i, Subgroup (Hl i)) (f : ∀ i, Hl i → ℂ) (T : List ι) (j : ι) (h : Hl j) : ℂ :=
  if j ∈ T then f j h else (V j : Set (Hl j)).indicator (1 : Hl j → ℂ) h
def prodF (p : ∀ i, Γ →* Hl i) (V : ∀ i, Subgroup (Hl i)) (f : ∀ i, Hl i → ℂ) (T : List ι) (x : Γ) : ℂ :=
  ∏ᶠ j, fac V f T j (p j x)
def comp (e : ∀ i, Hl i →* Γ) (KH : ∀ i, Subgroup (Hl i)) (f : ∀ i, Hl i → ℂ) (g : Γ → ℂ) (T : List ι) : Γ → ℂ :=
  T.foldr (fun i g' x => hint (KH i) fun m => f i m * g' (x * e i m)) g
end GlobalTheory.CompanionTheory.FinActSum
end


