-- Prove2me | solution 1 for GlobalTheory.T.exists_bounded_section_log_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:45.056924+00:00
-- url     : https://prove2.me/submissions/c326a2f5-033f-4c60-a971-ef2c01cabec2

import Mathlib
import Definitions.hex_7c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNorm
import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_b8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNormStatement
import Theorems.hex_54.hex_83.Thm_GlobalTheory_DivSecAtlas_isBdSec_atlasOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (m : ℕ) (C : Fin m → Closeds Y.X) (n : Fin m → Pts Y σ → ℝ), (∀ i, IsDivNorm (Y.an σ) (C i) (n i)) → (∀ i, genericPoint Y.X ∉ C i) → ∃ (L : LocPot (Pts Y σ)) (t : Pts Y σ → Pts Y σ → ℂ), IsBdSec (atlasOf Y σ) {z | ∃ i, under z ∈ C i} (fun z => Real.exp 1 - Real.log ((∏ i, n i z) ^ 2)) L t := by
  first | exact @GlobalTheory.DivSecAtlas.isBdSec_atlasOf | exact GlobalTheory.DivSecAtlas.isBdSec_atlasOf | (intros; apply GlobalTheory.DivSecAtlas.isBdSec_atlasOf <;> assumption)
end _root_.GlobalTheory.T
