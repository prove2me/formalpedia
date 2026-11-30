-- Prove2me | Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:59:06.326973+00:00
-- url     : https://prove2.me/theorems/3b19ee3a-f6e1-56a6-948a-450fbbe81e3a
-- title:
--   Cn One Lt Rd
-- statement:
--   Definitions and structural lemmas for Cn One Lt Rd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
def cn_kapBd (Cv : ℝ) {a : ℕ} (j : Fin a → ℕ) (p q n0 f : ℕ) (v res : ℝ) : ℝ :=
  ((Cv ^ dimN j n0 * (Vsph p * Vsph q / (Vsph (p - ∑ x, j x) * Vsph (q - ∑ x, j x) * ∏ x, Vsph (j x)))) ^ f *
      (Cv * v) ^ ((f : ℝ) * (dimN j n0 : ℝ) / 2) * ∏ x, ((Cv * v) ^ (j x ^ 2 * f) * res * Cv ^ f)) *
    (v ^ (-(((p + q : ℕ) : ℝ) ^ 2 - (n0 : ℝ) ^ 2) * (f : ℝ) / 2) * Cv ^ ((p + q) * f))
def cn_res (X : CData) : ℝ := NumberField.dedekindZeta_residue X.I.E
def cn_ResBound (X : CData) (Cres : ℝ) : Prop := cn_res X ≤ (Cres * Real.log X.I.rd) ^ (2 * X.I.f)
def CSize.KappaVol {X : CData} (S : CSize X) (Cv : ℝ) : Prop :=
  ∀ (J : ℕ) (c : Composition J), 1 ≤ J → J ≤ X.qq →
    S.kap J c ≤ cn_kapBd Cv c.blocksFun (X.I.n - X.qq) X.qq (X.I.n - 2 * J) X.I.f (X.I.rd / 2) (cn_res X)
end Formalism.MainNotions.LeviCoordinates
end


