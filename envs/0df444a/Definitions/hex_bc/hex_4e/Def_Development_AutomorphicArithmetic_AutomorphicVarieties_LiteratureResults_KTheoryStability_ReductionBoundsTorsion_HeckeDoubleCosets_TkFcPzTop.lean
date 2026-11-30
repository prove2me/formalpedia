-- Prove2me | Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:17:50.097538+00:00
-- url     : https://prove2.me/theorems/bc4ea223-b8d0-59c9-b811-23e102a1126d
-- title:
--   Tk Fc Pz Top
-- statement:
--   Definitions and structural lemmas for Tk Fc Pz Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeckeDoubleCosets/TkFcPzTop.lean

import Definitions.hex_09.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_EvFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
section Seq
variable {Y : Type}
def tk (n : ℕ) (f : ℕ → Y) : Fin n → Y := fun j => f j
def fc (l : ℕ) (f : ℕ → Y) : ℕ → Y := fun j => if j < l then f j else f (j + 1)
def pz (v : Y → Y) (i : ℕ) (f : ℕ → Y) : ℕ → Y := fun j => if j ≤ i then f j else v (f (j - 1))
def ext {m : ℕ} (y : Fin (m + 1) → Y) : ℕ → Y := fun j => y ⟨min j m, by omega⟩
variable (v : Y → Y) (f : ℕ → Y)
end Seq
def prismH {Y : Type} (v : Y → Y) (m : ℕ) (F : (Fin (m + 2) → Y) → ℝ) (y : Fin (m + 1) → Y) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * F (tk (m + 2) (pz v i (ext y)))
end PositivityTheory.KB.AffineStabilizerVanishing
end


