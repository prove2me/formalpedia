-- Prove2me | Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:19:54.588377+00:00
-- url     : https://prove2.me/theorems/a1fc6c5e-9668-49bf-9336-2cd12f2e0737
-- title:
--   Wu Decay
-- statement:
--   Definitions and structural lemmas for Wu Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/WuDecay.lean

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.WuDecay
def opn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖
variable {D : D7} (X : HidaSetting D)
def normInf (g : X.B.I.Ginf) : ℝ := ∏ v, opn (uMat (g v))
def nuInf (u : D.what₂.Word) (x : X.B.I.Ginf) : ℝ := ⨅ t : X.SinfU u, normInf X ((t : X.B.I.Ginf) * x)
def N1 : ℝ :=
  4 * (X.B.I.n : ℝ) ^ 2 * Real.sqrt (2 * ((Finset.univ.sup fun v => X.B.I.qAt v : ℕ) : ℝ))
def WuReprod (u : D.what₂.Word) : Prop :=
  ∃ (α : X.B.I.Ginf → ℂ) (Ωi : Set X.B.I.Ginf) (a : ℝ≥0), IsCompact Ωi ∧ (1 : X.B.I.Ginf) ∈ Ωi ∧
    Measurable α ∧ (∀ z, α z ≠ 0 → z ∈ Ωi) ∧ (∀ z, ‖α z‖ ≤ a) ∧
    ∀ x, Integrable (fun z => α z • X.Wu u (x * z)) (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧
      ∫ z, α z • X.Wu u (x * z) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = X.Wu u x
def WuWeighted (u : D.what₂.Word) : Prop :=
  ∫⁻ x, ‖X.Wu u x‖ₑ * ENNReal.ofReal (nuInf X u x ^ N1 X) ∂(X.nuQ u) < ⊤
def WuDecay : Prop := ∀ u : D.what₂.Word, WuReprod X u ∧ WuWeighted X u
def FoldOK (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter) : Prop :=
  (∃ Fs : Set X.B.I.GA, IsFundamentalDomain (Srat X u) Fs (X.B.I.muA X.B.μf)) ∧
  ∃ (Ω₀ : Set X.B.I.GA) (a : ℝ≥0), IsCompact Ω₀ ∧ (1 : X.B.I.GA) ∈ Ω₀ ∧ ∀ T : Cu X u hK,
    (∀ Ω : Set X.B.I.GA, IsCompact Ω → Ω₀ ⊆ Ω →
      Formalism.L2.SG.PoincareSeriesSquareIntegrable.IsFoldDatum (X.B.I.muA X.B.μf) (Srat X u) Ω a (Ph X u hK T)) ∧
    ∀ Ω : Set X.B.I.GA, IsCompact Ω → ∀ Fs : Set X.B.I.GA,
      IsFundamentalDomain (Srat X u) Fs (X.B.I.muA X.B.μf) →
        Formalism.L2.SG.PoincareSeriesSquareIntegrable.multiplicityLIntegral (X.B.I.muA X.B.μf) (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) Ω Fs (Ph X u hK T) < ⊤
end Formalism.L2.SG.WuDecay


