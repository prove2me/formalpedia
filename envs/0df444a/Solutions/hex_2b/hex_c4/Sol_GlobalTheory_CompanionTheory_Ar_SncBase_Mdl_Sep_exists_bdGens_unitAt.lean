-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep.exists_bdGens_unitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:34.697484+00:00
-- url     : https://prove2.me/submissions/e99c32a7-f5a3-427d-ae0f-b2abe101922a

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryGeneratorUnit
import Theorems.hex_f5.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_exists_form
import Theorems.hex_ba.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_exists_form_sep
import Theorems.hex_1c.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_chartQ_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (X : Scheme.{0}) (ξ : Sp Ω ⟶ X) (N : ℕ) (x : Fin (N + 1) → Ω) (c : Fin (N + 1)) (B : Set (Cpt ξ)) (p : Cpt ξ) (a : Ω), (∀ q ∈ B, Char0 ξ q) → Char0 ξ p → InChart ξ x c p → a ∈ Mdl.chartQ x c → unitAt ξ p a → (∀ q ∈ B, InChart ξ x c q → ¬ unitAt ξ q a) → ∃ G ∈ Mdl.bdGens ξ x B, unitAt ξ p (Mdl.ratEval x c G) := by
  intro Ω _ _ X ξ N x c B p a hB hp hc ha hu hnon
  obtain ⟨m, d, H, hm, hH, hv⟩ := exists_form x hc.1 ha
  exact exists_form_sep hB hp hc (fun q hq hcq => chartQ_le hq hcq ha) hu hnon hm hH hv
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
