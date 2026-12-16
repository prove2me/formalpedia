-- Prove2me | Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:39:45.853719+00:00
-- url     : https://prove2.me/theorems/d38ccd51-f412-5335-9ebd-a76c42fceee9
-- title:
--   Is LBLat LBAnd Tr Add
-- statement:
--   Definitions and structural lemmas for Is LBLat LBAnd Tr Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsLBLatLBAndTrAdd.lean

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
namespace GlobalTheory.LocM.LatGr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
theorem tan_of_flagAt {k : Type} [Field k] {x : Sp k ⟶ Z.X} {u : Vecs Dw (Y Z.i).t k} (h : Z.FlagAt x u) :
    ∀ σ i, IsTanAtG (Y Z.i).t (x ≫ Z.π) (u σ i) := by
  obtain ⟨a, φ, -, hf, -⟩ := h
  exact fun σ i => (hf.1 σ i).1
variable (hex : ∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
  ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val)
include hex
variable (hL : HasLatFlags Z L)
include hL
end GlobalTheory.LocM.LatGr


