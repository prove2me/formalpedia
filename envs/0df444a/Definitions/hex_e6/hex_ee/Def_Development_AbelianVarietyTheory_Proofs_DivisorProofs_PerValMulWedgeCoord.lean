-- Prove2me | Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:00:04.913067+00:00
-- url     : https://prove2.me/theorems/e6ee480b-f8c4-5031-bc05-c575db86d6a0
-- title:
--   Per Val Mul Wedge Coord
-- statement:
--   Definitions and structural lemmas for Per Val Mul Wedge Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerValMulWedgeCoord.lean

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open scoped Matrix
namespace GlobalTheory.DetLine.WedgePer
open GlobalTheory.DetLine.WedgeCoord GlobalTheory.ShFam.HodgeSeq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
  {c : Coeff l} {e : c.F →+* ℂ} {τ : E →+* ℂ} {Di : Datum H} {x : Hor.Idx D τ → Di.La}
  {hm : Matrix (Hor.Idx D τ) (Hor.Idx D τ) E} {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ} {P : Di.La →+ (Fin g → ℂ)}
  {W : Pad.Letter D → Fin g → ℂ} {Q : Di.La →+ (Pad.Letter D → ℂ)}
def dualMat (Hm : Matrix (Fin g) (Fin g) ℂ) (W : Pad.Letter D → Fin g → ℂ) (x : Hor.Idx D τ → Di.La)
    (Q : Di.La →+ (Pad.Letter D → ℂ)) : Matrix (Fin (D.mult (conjEmb τ))) (Hor.Idx D τ) ℂ :=
  Matrix.of fun j k => -(2 * Complex.I)⁻¹ *
    ∑ i, starRingEnd ℂ (Q (x k) ⟨conjEmb τ, i⟩ * herm Hm (W ⟨conjEmb τ, i⟩) (W ⟨conjEmb τ, j⟩))
def IsCoef (x : Hor.Idx D τ → Di.La) (Q : Di.La →+ (Pad.Letter D → ℂ)) (t : Hor.Idx D τ → ℂ)
    (s : Pad.Letter D → ℂ) : Prop :=
  (∀ i, s ⟨τ, i⟩ = ∑ k, t k * Q (x k) ⟨τ, i⟩) ∧
    ∀ j, starRingEnd ℂ (s ⟨conjEmb τ, j⟩) = ∑ k, t k * starRingEnd ℂ (Q (x k) ⟨conjEmb τ, j⟩)
end GlobalTheory.DetLine.WedgePer


