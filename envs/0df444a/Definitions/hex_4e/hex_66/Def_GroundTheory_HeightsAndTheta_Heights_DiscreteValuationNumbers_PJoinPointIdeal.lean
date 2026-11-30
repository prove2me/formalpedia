-- Prove2me | Definitions.hex_4e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinPointIdeal
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinPointIdeal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:36:31.331678+00:00
-- url     : https://prove2.me/theorems/4e666262-31af-483f-b855-ce5ead9668ef
-- title:
--   PJoin Point Ideal
-- statement:
--   Definitions and structural lemmas for PJoin Point Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PJoinPointIdeal.lean

import Mathlib
import Definitions.hex_49.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsJoinPointIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx ptCoord liftVar joinCoord mcIdeal mcMap)
namespace JoinPointIdeal
noncomputable section
variable {K : Type} {ι : K → Type}
def joinIdx : (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) ≃ Unit ⊕ (Σ k, ι k) where
  toFun
    | ⟨.inl k, i⟩ => .inr ⟨k, i⟩
    | ⟨.inr _, _⟩ => .inl ()
  invFun
    | .inr p => ⟨.inl p.1, p.2⟩
    | .inl _ => ⟨.inr (), (0 : Fin 1)⟩
  left_inv := by
    rintro ⟨(k | ⟨⟩), i⟩
    · rfl
    · show (⟨.inr (), (0 : Fin 1)⟩ : Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) = ⟨.inr (), i⟩
      congr 1
      exact (Fin.fin_one_eq_zero i).symm
  right_inv := by
    rintro (⟨⟩ | p) <;> rfl
variable (R : Type) [CommRing R]
def srcEquiv : MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R ≃+*
    MvPolynomial Unit (MvPolynomial (Σ k, ι k) R) :=
  (renameEquiv R joinIdx).toRingEquiv.trans (sumRingEquiv R Unit (Σ k, ι k))
def tgtEquiv (Ω : Type) [CommRing Ω] : MvPolynomial (K ⊕ Unit) Ω ≃+* MvPolynomial Unit (MvPolynomial K Ω) :=
  (renameEquiv Ω (Equiv.sumComm K Unit)).toRingEquiv.trans (sumRingEquiv Ω Unit K)
variable (Ω : Type) [Field Ω] [Algebra R Ω]
end
end JoinPointIdeal
end GroundTheory.Heights₂.Heights.NumbersDVR


