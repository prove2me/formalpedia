-- Prove2me | Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:30:34.783076+00:00
-- url     : https://prove2.me/theorems/0503c1b9-3c6d-40af-8ebf-c6f8cc27c9d6
-- title:
--   Mt Type
-- statement:
--   Definitions and structural lemmas for Mt Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MtType.lean

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KerJ
open Formalism.BasicNotions Formalism.MainNotions NumberField
def MtType {D : D7} (u : D.what₂.Word) (mt : ℕ → D.Dt →* ℂˣ) : Prop :=
  letI := D.host.cmStar
  ∀ (i : ℕ) (h : i < D.R.m), (∀ k ∈ D.UO, ∃ n : ℕ, 0 < n ∧ mt (i + 1) k ^ n = 1) ∧
    ∃ e : D.what₂.Tau → ℤ, (∀ τ, ((e τ : ℤ) : ℚ) = (D.hcW u τ).e ⟨i, h⟩) ∧
      ∀ z : unitary D.host.E, ((mt (i + 1) (D.e1Dt z) : ℂˣ) : ℂ) = ∏ τ, TaylorLogMetric.embT D τ (z : D.host.E) ^ e τ
def MtIs {D : D7} {C : Formalism.L2.Host.CharFrame D} (Dt : Formalism.L2.Host.DtTied D C) {nch : NChoice D}
    (Tp : Formalism.L2.Host.TupTied D C nch) (μ : D.what₂.Tup) (mt : ℕ → D.Dt →* ℂˣ) : Prop :=
  ∀ (j : Fin D.R.m) a, Formalism.L2.Host.IsFinIdele a → mt (j.1 + 1) (Dt.eDt a) = (Tp.tup μ j).1 a
end GlobalTheory.KerJ


