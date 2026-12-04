-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellCongr.leviEmb_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:50:34.978494+00:00
-- url     : https://prove2.me/submissions/e0cff1d1-1908-404f-8791-372cd9f8d75a

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecomposition
import Theorems.hex_1c.hex_3e.Thm_GlobalTheory_CompanionTheory_CellCongr_levR_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.EmptyFirstBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellCongr
open Matrix
variable {R : Type} [CommRing R] {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] [LinearOrder α]
  {d d' : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Fintype (d' a)]
  [∀ a, DecidableEq (d' a)]
namespace GlobalTheory.CompanionTheory.CellCongr
theorem _root_.solution (e : (Σ a, d a) ≃ n) (e' : (Σ a, d' a) ≃ n) (h : ∀ a, d a ≃ d' a) (t : Levi R d) :
    reindexGL (sg e e' h) (leviEmb R e t) = leviEmb R e' (levR R h t) := by
  apply Units.ext
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := e'.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := e'.surjective y
  obtain ⟨i, rfl⟩ := (h a).surjective i
  obtain ⟨j, rfl⟩ := (h b).surjective j
  rw [reindex_sg_apply]
  by_cases hab : a = b
  · subst hab
    rw [leviEmb_apply_same, leviEmb_apply_same, levR_apply]
  · rw [leviEmb_apply_ne R e _ hab, leviEmb_apply_ne R e' _ hab]
end GlobalTheory.CompanionTheory.CellCongr
