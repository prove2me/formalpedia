-- Prove2me | Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InSOfParts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InSOfParts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:30:30.62963+00:00
-- url     : https://prove2.me/theorems/29258192-a1cb-59e7-bb1d-60ad377a1253
-- title:
--   In SOf Parts
-- statement:
--   Definitions and structural lemmas for In SOf Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InSOfParts.lean

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
namespace GlobalTheory.RegEst
variable {e : ℕ} {ι : Type} [Fintype ι] {N : ℕ}
def InSPart (M : Man e) (Q : (ι → Fin N → ℝ) → ℝ → ℝ → ℝ → Fin (M.n + 1) → Prop) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ u, Dom u → ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ l : ℝ, l = (s ^ 2)⁻¹ →
    ∀ σ, Q u s l C σ
def CurvPart {M : Man e} (F : An M ι N) : Prop := InSPart M fun u s l C σ =>
  (M.A σ).Smooth (F.phS u s σ) ∧
    IsPsh (M.A σ) (F.th u σ + LocPot.ofFun (F.phS u s σ) + (M.Om σ).rsmul (C * ‖u‖ * (Real.log l / l)))
def BdPart {M : Man e} (F : An M ι N) : Prop := InSPart M fun u s l C σ => ∀ x,
  (-(C * ‖u‖ * Real.log l) - C * ‖u‖ ≤ F.phS u s σ x ∧ F.phS u s σ x ≤ C * ‖u‖) ∧
    (x ∉ M.Z σ → F.ph u σ x ≤ F.phS u s σ x)
def ClosePart {M : Man e} (F : An M ι N) : Prop := InSPart M fun u s l C σ => ∀ x, x ∉ M.Z σ →
  (M.r σ x ≤ l → F.phS u s σ x ≤ F.ph u σ x + C * ‖u‖ * Real.exp (-l / 3) + C * ‖u‖ * (Real.log l / l)) ∧
    F.phS u s σ x ≤ F.ph u σ x + C * ‖u‖ * Real.exp (-l / 3) + C * ‖u‖ * (Real.log l / l) * M.r σ x
end GlobalTheory.RegEst
end


