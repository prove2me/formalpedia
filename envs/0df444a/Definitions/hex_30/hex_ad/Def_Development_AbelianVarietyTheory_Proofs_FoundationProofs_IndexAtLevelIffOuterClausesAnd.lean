-- Prove2me | Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:55:08.183346+00:00
-- url     : https://prove2.me/theorems/30ad91d1-9db1-525b-9b90-791b372d57d0
-- title:
--   Index At Level Iff Outer Clauses And
-- statement:
--   Definitions and structural lemmas for Index At Level Iff Outer Clauses And, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
section General
end General
variable (D : D7) (u : D.what₂.Word)
def incl (w : D.what₂.places.Pl) : LT.Sram D u w →ₗ[LT.Ow D w] (D.fm u).ramSub where
  toFun x := ⟨x.1, x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def URamStable (v : (D.mem u).A.vT) : Prop :=
  ∀ x ∈ (D.fm u).ramSub, ∃ y ∈ (D.fm u).ramSub, (D.fm u).emb 0 y = LT.Uop D u 0 v ((D.fm u).emb 0 x)
def IndexWith (bd : D.what₂.places.Pl → ℝ) : Prop :=
  ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T →
    LT.Nlam D u w ≤ LT.Sram D u w ∧
    ∃ l : ℕ, lengthN_vw D u w = (l : ℕ∞) ∧ (l : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * bd w
def TopsStable : Prop :=
  ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T → ∀ v ∈ LT.VVT D u w, URamStable D u v
def boundMax_vp (w : D.what₂.places.Pl) : ℝ :=
  (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w,
    ((product_first_zeroth_parts.amax D u : ℝ) / D.R.k + 2 * (Wtau D u ((D.fm u).tauOf w v) : ℝ) + D.R.k +
      ((D.fm u).bTop ((D.fm u).tauOf w v) : ℝ))
def boundPrice_vp (w : D.what₂.places.Pl) : ℝ :=
  (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w,
    ((product_first_zeroth_parts.amax D u : ℝ) / D.R.k + 3 * (Wtau D u ((D.fm u).tauOf w v) : ℝ) + D.R.k)
def OuterClauses : Prop :=
  ∀ w, product_first_zeroth_parts.OverT D u w →
    product_first_zeroth_parts.Nlam D u w ≤ product_first_zeroth_parts.Sram D u w ∧
    (∃ n : ℕ, product_first_zeroth_parts.len D u w (product_first_zeroth_parts.Sram D u w) (product_first_zeroth_parts.Nlam D u w) = n ∧
      (n : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * (D.R.m * D.duS u * ∑ v ∈ product_first_zeroth_parts.VV D u w,
        ((product_first_zeroth_parts.amax D u : ℝ) / D.R.k + 2 * product_first_zeroth_parts.Wt D u ((D.fm u).tauOf w v) + D.R.k +
          (D.fm u).bTop ((D.fm u).tauOf w v))))
def MiddleClause (C : ℝ) : Prop :=
  ∀ w, product_first_zeroth_parts.OverT D u w →
    ∃ e : ℕ, (e : ℝ) ≤ D.R.m * (4 * ∑ τ, (product_first_zeroth_parts.Wt D u τ : ℝ) + C * D.R.f * D.R.N D.R.m) +
        ∑ v ∈ product_first_zeroth_parts.VV D u w, ((D.R.t : ℝ) + 1 + 2 * product_first_zeroth_parts.Wt D u ((D.fm u).tauOf w v) + C * D.R.N D.R.m) *
          ((D.R.m : ℝ) * (D.R.m + 1) / 2) ∧
      product_first_zeroth_parts.Into D u w (fun φ => product_first_zeroth_parts.tpow D u e • product_first_zeroth_parts.colT D u φ) (product_first_zeroth_parts.Nlam D u w) ((D.fm u).S D.R.m w)
end GlobalTheory.LevelIndexCompare
end


