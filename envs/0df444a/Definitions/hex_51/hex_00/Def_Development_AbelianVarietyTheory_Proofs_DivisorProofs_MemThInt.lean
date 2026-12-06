-- Prove2me | Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:07:51.967311+00:00
-- url     : https://prove2.me/theorems/51009c2f-5b87-5a37-9b7b-df3e25f43091
-- title:
--   Mem Th Int
-- statement:
--   Definitions and structural lemmas for Mem Th Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemThInt.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.TowerInt
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
abbrev reJ {m : ℕ} (Y Z : Spc F E m) : Spc F E m := ⟨Y.J, Z.L, Z.θ, Z.bas⟩
variable (σ) in

def ThInt (B : Base F E) (χX χW : Chr F E) {m : ℕ} (Y : Spc F E m) (n r s : ℕ) : Set (UA σ Y.J → ℂ) :=
  {T | ∃ (X : Spc F E n) (Z : Spc F E m) (M : Model σ X (reJ Y Z)) (om : Rep σ X (reJ Y Z)) (r' s' : ℕ),
    IsPair B M χX χW om r s r' s' ∧ ∃ Φ ∈ schA F (Fin n × Fin m), T = M.I om Φ}
variable (σ) in

def towerSpan (B : Base F E) (χX χW : Chr F E) {m : ℕ} (Y : Spc F E m) (a p j : ℕ) : Submodule ℂ (UA σ Y.J → ℂ) :=
  Submodule.span ℂ {T | ∃ r ≤ j, T ∈ ThInt σ B χX χW Y (a - 2 * r) (a - p - r) (p - r)}
end GlobalTheory.ThK.TowerInt
end


