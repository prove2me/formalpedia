-- Prove2me | Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:55:06.22418+00:00
-- url     : https://prove2.me/theorems/90a42cc4-a138-57ee-b434-c3e3e6ea7269
-- title:
--   Witt Index Parallel
-- statement:
--   Definitions and structural lemmas for Witt Index Parallel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/WittIndexParallel.lean

import Mathlib
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel
open Formalism.BasicNotions Formalism.BasicNotions.TH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ParallelSig {D : D7} (V : HSp D) (p q : ℕ) : Prop :=
  ∀ τ : D.host.E →+* ℂ, Formalism.UG.HasSignature (V.gram.map τ) p q
def nu (m j : ℕ) : ℕ := if j < m then ⌈((m : ℚ) - 1 - j) / 2⌉₊ else 0
def OddRankWitt (D : D7) : Prop :=
  ∀ (V : HSp D) (p q : ℕ), Odd V.rank → p + q = V.rank → q < p → ParallelSig V p q →
    Formalism.MainNotions.KudlaSiegelWeil.WittIdx V q
def RowSpaceWitt (D : D7) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ D.R.m → Formalism.MainNotions.KudlaSiegelWeil.WittIdx (D.sp.W j : HSp D) (D.R.m - j)
def ChainWitt (D : D7) : Prop :=
  ∀ t : ℕ, Odd t → D.R.r + 5 ≤ t → ∀ j : ℕ, j ≤ D.R.m →
    ∀ (Y : HSp D) (p : ℕ), Y.rank = D.R.r + j * t → p + nu D.R.m j = D.R.r + j * t →
      ParallelSig Y p (nu D.R.m j) →
        Formalism.MainNotions.KudlaSiegelWeil.WittIdx Y (nu D.R.m j) ∧
        ((nu D.R.m j : ℚ) ≤ (D.R.m : ℚ) / 2 ∧ (D.R.m : ℚ) / 2 < (t : ℚ) / 2) ∧
        (1 ≤ j → (nu D.R.m j : ℚ) ≤ (D.R.m : ℚ) / 2 - 1)
def WittIndexStatement : Prop :=
  ∀ D : D7, OddRankWitt D ∧ RowSpaceWitt D ∧ ChainWitt D
theorem parallelSig_of_sigOK {D : D7} {V : HSp D} {p q : ℕ} (h : V.SigOK) (hs : ∀ τ, V.sig τ = (p, q)) :
    ParallelSig V p q := fun τ => by
  have := h τ
  rwa [hs τ] at this
example (D : D7) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    Odd (D.sp.W j).rank ∧ (D.R.k + j - 1) + (D.R.m - j) = (D.sp.W j).rank ∧ D.R.m - j < D.R.k + j - 1 ∧
      ParallelSig (D.sp.W j : HSp D) (D.R.k + j - 1) (D.R.m - j) := by
  have hr := D.sp.W_rank j h1 h2
  have hk := D.R.m_add_three_le_k
  obtain ⟨a, ha⟩ := D.R.k_even
  obtain ⟨b, hb⟩ := D.R.m_even
  unfold Ranks.r at hr
  refine ⟨⟨a + b - 1, by omega⟩, by omega, by omega,
    parallelSig_of_sigOK (D.sp.W_sig j) (D.sp.W_sigval j h1 h2)⟩
end GlobalTheory.IndefiniteRowSideFullHecke.WittIndexParallel
end


