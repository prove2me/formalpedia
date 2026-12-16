-- Prove2me | Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:47:20.044346+00:00
-- url     : https://prove2.me/theorems/f4e67dd0-fac9-5aa6-805f-62e20fe7ebd7
-- title:
--   Not Flat Exists Of Is Empty
-- statement:
--   Definitions and structural lemmas for Not Flat Exists Of Is Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotFlatExistsOfIsEmpty.lean

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_AllWt_lieFacZ_pos
import Theorems.hex_df.hex_1d.Thm_GlobalTheory_FlatLine_hasPts
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatLine.Model
open NumberField IsDedekindDomain Module AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
def twoFr (Ψ : Finset (E →+* ℂ)) (r : ℕ) : Frame Ψ r := fun _ => ((2 : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) :)
def rescale {Z : Comp Xo c} {la : Weight Dw} {δ : HeightOneSpectrum (𝓞 c.F) → ℝ} (s : ConstSec U x Z la δ) (x' : ℝ) :
    ConstSec U x' Z la δ :=
  { s with
    cInf := (fun _ => lieFacZ Dw x' (wtOf Dw la 0) / lieFacZ Dw x (wtOf Dw la 0)) * s.cInf
    cInf_pos := fun σ => mul_pos (div_pos (lieFacZ_pos _ _) (lieFacZ_pos _ _)) (s.cInf_pos σ)
    norm_inf := fun σ => image_eq_singleton_iff.2 ⟨(s.hasPts.1 σ).1, fun z hz => by
      have := (lieFacZ_pos (Dw := Dw) x (wtOf Dw la 0)).ne'
      rw [Pi.mul_apply, ← s.homN_eq hz, homN, homN]; field_simp⟩ }
end GlobalTheory.FlatLine.Model


