-- Prove2me | Definitions.hex_ef.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeLength
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeLength
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:55.944454+00:00
-- url     : https://prove2.me/theorems/ef12fa05-a825-5908-81a4-a4a35e049227
-- title:
--   Hodge Length
-- statement:
--   Definitions and structural lemmas for Hodge Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HodgeLength.lean

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open NumberField ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
section Herm
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
def HermDatum.hodgeVec (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → Em) →+ EuclideanSpace ℂ (Ψ × Fin N) where
  toFun v := WithLp.toLp 2 fun p =>
    (Real.sqrt (2 * ‖A.emb p.1 A.ξ‖) : ℂ) * ((P p.1)⁻¹ *ᵥ fun a => A.emb p.1 (v a)) p.2
  map_zero' := by
    ext p
    have h0 : (fun a => A.emb p.1 ((0 : Fin N → Em) a)) = 0 := by
      ext
      simp
    simp only [h0]
    simp
  map_add' v w := by
    ext p
    have h0 : (fun a => A.emb p.1 ((v + w) a)) = (fun a => A.emb p.1 (v a)) + fun a => A.emb p.1 (w a) := by
      ext
      simp
    simp only [h0]
    simp [Matrix.mulVec_add, mul_add]
def HermDatum.hodgeLen (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → Em) : ℝ :=
  ‖A.hodgeVec P v‖
def HermDatum.firstMin (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  sInf {x | ∃ v ∈ A.L, v ≠ 0 ∧ A.hodgeLen P v = x}
end Herm
variable (Em : Type) [Field Em] [NumberField Em] in

def IsConjRadius (vr : ℝ) : Prop :=
  ∃ s : Finset (𝓞 Em), Submodule.span ℚ ((fun α : 𝓞 Em => (α : Em)) '' (s : Set (𝓞 Em))) = ⊤ ∧
    ∀ α ∈ s, ∀ σ : Em →+* ℂ, ‖σ (α : Em)‖ ≤ vr
namespace FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
def hodgeLen (z : (Σ k, ι k) → ℂ) (v : Fin D.N → Em) : ℝ :=
  D.herm.hodgeLen (D.per z) v
def firstMin (z : (Σ k, ι k) → ℂ) : ℝ :=
  D.herm.firstMin (D.per z)
end FullerData
namespace Gauss
end Gauss
namespace LineFuller
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
end LineFuller
end GroundTheory.Heights₂.Heights.NineStatements


