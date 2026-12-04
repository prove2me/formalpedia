-- Prove2me | Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
-- name    : Formalism_LocalToGlobal_Columns_ChainLawPhiA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:37.697043+00:00
-- url     : https://prove2.me/theorems/59c56cb6-8617-5fb7-8701-8d2021a0f755
-- title:
--   Chain Law Phi A
-- statement:
--   Definitions and structural lemmas for Chain Law Phi A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
section ClPfNat
variable {k₀ rS r t : ℕ}
end ClPfNat
section ClPfCore
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
def clPfPat (k₀ rS r t N A : ℕ) (X : ℕ → ℕ → k) : Prop :=
  (∀ p', p' < r → X p' p' = 1) ∧
    ∀ p p', p < N → p' < A → p ≠ p' → X p p' ≠ 0 →
      p < A ∧ betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t p' ∧ ¬ (p' = k₀ + rS ∧ p < k₀)
def clPfMul (N : ℕ) (X Y : ℕ → ℕ → k) : ℕ → ℕ → k := fun p p' => ∑ u ∈ Finset.range N, X p u * Y u p'
def clPfS (k₀ r : ℕ) (X : ℕ → ℕ → k) : k :=
  ∑ i ∈ Finset.range (k₀ - 1), X i (i + 1) + ∑ i ∈ Finset.range (r - k₀ - 1), X (k₀ + i) (k₀ + i + 1)
def diagonalBlockMatrix (r t i : ℕ) (X : ℕ → ℕ → k) : Matrix (Fin t) (Fin t) k := Matrix.of fun s s' => X (r + i * t + s.1) (r + i * t + s'.1)
def clPfTop (A : ℕ) (X : ℕ → ℕ → k) : Matrix (Fin A) (Fin A) k := Matrix.of fun s s' => X s.1 s'.1
def clPfUV {K : Type} [Field K] (χ : kˣ →* Kˣ) (a : k) : K := by
  classical
  exact if h : IsUnit a then ((χ h.unit : Kˣ) : K) else 0
def clPfLam {K : Type} [Field K] (ψ₀ : AddChar k K) (χ : ℕ → kˣ →* Kˣ) (k₀ r t J : ℕ) (X : ℕ → ℕ → k) : K :=
  ψ₀ (clPfS k₀ r X) * ∏ i ∈ Finset.range J, clPfUV (χ i) (diagonalBlockMatrix r t i X).det
end ClPfCore
end Formalism.L2.Col


