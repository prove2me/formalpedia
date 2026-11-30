-- Prove2me | Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CuspidalFrames
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CuspidalFrames
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:00:20.008366+00:00
-- url     : https://prove2.me/theorems/bff5717a-8101-4ce6-8e44-567fb44df686
-- title:
--   Cuspidal Frames
-- statement:
--   Definitions and structural lemmas for Cuspidal Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/CuspidalFrames.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspidalFrames
open Formalism.MainNotions.S GlobalTheory.Count
def IsCuspidalFrame (B : RowsAut) (Rφ : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund)
    (T : Fin B.D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund)) : Prop :=
  (∀ i, T i ∈ B.I.eHom B.σs B.μf B.fund B.R B.Re) ∧
    (∀ i, T i ∈ B.I.HomS B.σs B.μf B.fund B.R) ∧
    (∀ i u, ‖T i u‖ = ‖u‖) ∧
    (∀ i j, i ≠ j → ∀ u u', ⟪T i u, T j u'⟫_ℂ = 0) ∧
    Submodule.span ℂ (Set.range T) = B.I.eHom B.σs B.μf B.fund B.R B.Re ∧
    (∀ i u, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T i u))) ∧
    (∀ i u, ∀ k ∈ B.I.Kg B.g, B.R (1, k) (T i u) = T i u) ∧
    Orthonormal ℂ (fun i => T i (B.tens B.w)) ∧
    Submodule.span ℂ (Set.range fun i => T i (B.tens B.w)) = LinearMap.range Rφ.toLinearMap
def CuspidalIntertwiners : Prop :=
  ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (h : ℝ),
    IsDSData B d → SigIs B p q → 1 ≤ min p q → 1 ≤ B.g → GapGe B h →
    40 * (B.I.n : ℝ) ^ 2 * Real.sqrt ((min p q : ℕ) : ℝ) ≤ h →
    16 * (B.I.n : ℝ) * ((min p q : ℕ) : ℝ) ^ ((3 : ℝ) / 2) < h →
    ∃ Rφ : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund,
      B.I.IsRConv B.μf B.fund B.R (phe B d) Rφ ∧
        ∃ T : Fin B.D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund), IsCuspidalFrame B Rφ T
end GlobalTheory.IndefiniteRowSideFullHecke.CuspidalFrames


