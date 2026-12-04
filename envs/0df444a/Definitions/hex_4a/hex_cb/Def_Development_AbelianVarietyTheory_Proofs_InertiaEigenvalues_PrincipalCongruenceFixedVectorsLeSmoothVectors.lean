-- Prove2me | Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:33:02.16022+00:00
-- url     : https://prove2.me/theorems/4acb669e-ad4f-5052-8e49-473e611e7db7
-- title:
--   Principal Congruence Fixed Vectors Le Smooth Vectors
-- statement:
--   Definitions and structural lemmas for Principal Congruence Fixed Vectors Le Smooth Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrincipalCongruenceFixedVectorsLeSmoothVectors.lean

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_5c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChainStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SerSys.TameGen
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp CategoryTheory
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
def IsSC (ρ : GLRep g) : Prop := 0 < ρ.1 ∧ IsIrrRep ρ.2.ρ ∧ PRep.IsSupercuspidal ρ.2.ρ
def Inflates {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V)
    (τ : FDRep ℂ (Gn g n)) : Prop :=
  ∃ φ : τ →ₗ[ℂ] V, φ ≠ 0 ∧ ∀ (k : GL (Fin n) ℤ_[g]) (w : τ), φ (τ.ρ (red g n k) w) = π (inc g n k) (φ w)
def liftPoly (teich : Formalism.CyclotomicNorms.Fbar g → ℂ) (f : (ZMod g)[X]) : ℂ[X] :=
  ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (teich x)).prod
def SupportCompat {LP : Type} (ine : LP → ℂ[X]) (rec : GLRep g → LP) : Prop :=
  ∀ π : GLRep g, IsIrrRep π.2.ρ → PRep.IsSmooth π.2.ρ →
    ∃ L : List (GLRep g), InInd π L ∧ (∀ ρ ∈ L, IsSC ρ) ∧ ine (rec π) = (L.map fun ρ => ine (rec ρ)).prod
def DepthZeroCuspidal (g : ℕ) [Fact g.Prime] : Prop :=
  ∀ ρ : GLRep g, IsSC ρ → fixK1 ρ.2.ρ ≠ ⊥ → FiniteGL.IsCuspidal (repK ρ.2.ρ)
def Pinned (S : Sys g) (teich : Formalism.CyclotomicNorms.Fbar g → ℂ) {LP : Type} (ine : LP → ℂ[X]) (rec : GLRep g → LP) : Prop :=
  ∀ ρ : GLRep g, IsSC ρ → ∀ τ : FDRep ℂ (Gn g ρ.1), Simple τ → FiniteGL.IsCuspidal τ.ρ → Inflates ρ.2.ρ τ →
    ∀ f, Representation.asAlgebraHom τ.ρ (S.e ρ.1 f) = 1 → ine (rec ρ) = liftPoly teich f
def TameParam (L : LabelDatum g) {LP : Type} (ine : LP → ℂ[X]) (rec : GLRep g → LP) : Prop :=
  ∀ ρ : GLRep g, IsSC ρ → ∀ (τ : FDRep ℂ (Gn g ρ.1)) (P : (ZMod g)[X]), IsCuspOf L P τ.character →
    Inflates ρ.2.ρ τ → ine (rec ρ) = liftPoly L.teich P
def LabelsCusp (S : Sys g) (L : LabelDatum g) : Prop :=
  ∀ (d : ℕ) (τ : FDRep ℂ (Gn g d)) (P : (ZMod g)[X]), IsCuspOf L P τ.character →
    Representation.asAlgebraHom τ.ρ (S.e d P) ≠ 0
end GlobalTheory.SerSys.TameGen


