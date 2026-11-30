-- Prove2me | Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:36:34.335322+00:00
-- url     : https://prove2.me/theorems/bfd99275-2234-4ae5-b130-e0277370ef98
-- title:
--   Cell Def
-- statement:
--   Definitions and structural lemmas for Cell Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellDef.lean

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
section Mat
variable {K : Type} [Field K] {n : ℕ}
def StrictUp (A : Matrix (Fin n) (Fin n) K) : Prop := ∀ a b : Fin n, b ≤ a → A a b = 0
def supSum (A : Matrix (Fin n) (Fin n) K) : K :=
  ∑ a : Fin n, if h : a.val + 1 < n then A a ⟨a.val + 1, h⟩ else 0
def mono (σ : Fin n → Fin n) (t : Fin n → K) : Matrix (Fin n) (Fin n) K := fun a b => if a = σ b then t b else 0
def MatRel [StarRing K] (Z : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ A A' : Matrix (Fin n) (Fin n) K, StrictUp A → StrictUp A' → Aᴴ * Z + Z * A' = 0 → supSum A = star (supSum A')
end Mat
def RelevanceUnipotentInvariant : Prop :=
  ∀ (K : Type) [Field K] [StarRing K] (n : ℕ) (L Z U : Matrix (Fin n) (Fin n) K), IsLoUni L → IsUpUni U →
    MatRel (L * Z * U) → MatRel Z
def ColumnScalingBruhatShape : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (ε : Fin n → K) (L U : Matrix (Fin n) (Fin n) K) (σ : Fin n → Fin n) (t : Fin n → K),
    (∀ b, ε b ≠ 0) → IsUpUni U →
    ∃ U' : Matrix (Fin n) (Fin n) K, IsUpUni U' ∧
      (fun a b => ε b * (L * mono σ t * U) a b) = L * mono σ (fun b => ε b * t b) * U'
def BruhatDecomposition : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (Z : Matrix (Fin n) (Fin n) K), Z.det ≠ 0 →
    ∃ (L U : Matrix (Fin n) (Fin n) K) (σ : Fin n → Fin n) (t : Fin n → K), IsLoUni L ∧ IsUpUni U ∧
      Function.Bijective σ ∧ (∀ b, t b ≠ 0) ∧ Z = L * mono σ t * U
def RelevantMonomialConsecutive : Prop :=
  ∀ (K : Type) [Field K] [StarRing K] (n : ℕ) (σ : Fin n → Fin n) (t : Fin n → K), Function.Bijective σ →
    (∀ b, t b ≠ 0) → MatRel (mono σ t) →
    ∀ c b : Fin n, c < b → (σ c).val = (σ b).val + 1 → b.val = c.val + 1 ∧ t b = -t c
def MonomialMatrixIsPoint : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (σ : Fin n → Fin n) (τ : Fin n → K), Function.Bijective σ → (∀ b, τ b ≠ 0) →
    (∀ c b : Fin n, c < b → (σ c).val = (σ b).val + 1 → b.val = c.val + 1 ∧ τ b = τ c) →
    ∃ p : Point K n, ptMat p = mono σ τ
def SchurComplementCellExtension : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Point K n),
    IsInCell (M.submatrix Fin.castSucc Fin.castSucc) p → (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 → M.det ≠ 0 →
      ∃ p' : Point K (n + 1), IsInCell M p'
def LeadingBlocksRelevant : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [NumberField E] [StarRing E] [Algebra K E] (S : Formalism.BasicNotions.HSpace E) (r : ℕ)
    (T T' : E) (F : FlagG S r T) (F' : FlagG S r T'),
    (∀ x : E, algebraMap K E (Algebra.trace K E x) = x + star x) →
    (∀ y : S.V, (∀ a, S.hT (F.fvec a) y = 0) → S.hT y y = 0 → y ∈ F.X) →
    (∀ y : S.V, (∀ a, S.hT (F'.fvec a) y = 0) → S.hT y y = 0 → y ∈ F'.X) →
    Relevant K F F' → ∀ (j : ℕ) (hj : j ≤ r + 1), ((j ≤ r ∧ Dl F F' j ≠ 0) ∨ (j = r + 1 ∧ Gflag F F' ≠ 0)) →
      MatRel ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))
end Formalism.MainNotions.BridgeLemma
end


