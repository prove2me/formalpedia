-- Prove2me | Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:19:22.69976+00:00
-- url     : https://prove2.me/theorems/bac0c3a4-a38f-5ae1-8571-e312184e9c6f
-- title:
--   Right Sub
-- statement:
--   Definitions and structural lemmas for Right Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/RightSub.lean

import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions
namespace UpperTheory.TP.RP
abbrev PP (n d : ℕ) : Type := Formalism.BasicNotions.TH.Pol n 0 d 0
def xv {n d : ℕ} (i : Fin n) (j : Fin d) : PP n d := X (Sum.inl i, Sum.inl j)
def leftSub {n d : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : PP n d →ₐ[ℂ] PP n d :=
  aeval fun l => match l with
    | (Sum.inl b, Sum.inl c) => ∑ a, C (g a b) * xv a c
    | l => X l
def rightSub {n d : ℕ} (h : Matrix (Fin d) (Fin d) ℂ) : PP n d →ₐ[ℂ] PP n d :=
  aeval fun l => match l with
    | (Sum.inl b, Sum.inl c) => ∑ a, C (h a c) * xv b a
    | l => X l
def act1 {n d : ℕ} (c : ℤ) (g : GL (Fin n) ℂ) : Module.End ℂ (PP n d) :=
  detPow ℂ n g c • (leftSub g.1).toLinearMap
def act2 {n d : ℕ} (c : ℤ) (h : GL (Fin d) ℂ) : Module.End ℂ (PP n d) :=
  detPow ℂ d h c • (rightSub h.1).toLinearMap
def ofTall {n d : ℕ} : MvPolynomial (Fin d × Fin n) ℂ →ₐ[ℂ] PP n d := rename fun v => (Sum.inl v.2, Sum.inl v.1)
def joint {n d : ℕ} (h : n ≤ d) (μ : Fin n → ℕ) : PP n d := ofTall (Formalism.GradedWeylDivisibility.hw ℂ h μ)
end UpperTheory.TP.RP
end


