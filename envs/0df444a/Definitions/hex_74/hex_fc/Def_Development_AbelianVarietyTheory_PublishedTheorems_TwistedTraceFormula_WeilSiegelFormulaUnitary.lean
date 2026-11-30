-- Prove2me | Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:01.310139+00:00
-- url     : https://prove2.me/theorems/74fc9993-4bc8-5c17-a9bc-2e32a47232c8
-- title:
--   Weil Siegel Formula Unitary
-- statement:
--   Definitions and structural lemmas for Weil Siegel Formula Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/WeilSiegelFormulaUnitary.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SiegelFormula
variable {D : D7}
def coord {d m n : ℕ} (ε : Module.Basis (Fin d) D.host.F D.host.E) (x : Mx D m n) :
    Fin m × Fin n × Fin d → AF D.host.F :=
  fun p => (Algebra.TensorProduct.basis (AF D.host.F) ε).repr (x p.1 p.2.1) p.2.2
def invPt (B : HSp D) {a : ℕ} (h : GA D B) (ξ : Matrix (Fin B.rank) (Fin a) D.host.E) : Mx D B.rank a :=
  HMul.hMul (Formalism.L2.Theta.mt B h⁻¹) (ξ.map (incA D))
def absTheta (B : HSp D) {a : ℕ} (φ : Mx D B.rank a → ℂ) (h : GA D B) : ℝ≥0∞ :=
  ∑' ξ : Matrix (Fin B.rank) (Fin a) D.host.E, ‖φ (invPt B h ξ)‖ₑ
def absThetaInt (B : HSp D) (m : Measure (GA D B)) {a : ℕ} (φ : Mx D B.rank a → ℂ) : ℝ≥0∞ :=
  ∫⁻ q, descend (GQ B) (absTheta B φ) q ∂autMeasure B m
def pureS {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (g : WeilM.SB (κ → FiniteAdeleRing (𝓞 F) F))
    (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) : WeilM.schA F κ :=
  ⟨WeilM.pureA F f g, Submodule.subset_span ⟨f, g, g.2, rfl⟩⟩
def IsContSeminorm {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ν : Seminorm ℂ (WeilM.schA F κ)) : Prop :=
  ∀ g, Continuous fun f => ν (pureS g f)
def lagr (A B : HSp D) (y : Mx D B.rank A.rank) : WO (dblSp A) B :=
  Matrix.of fun i => pairVec finSumFinEquiv (y i) (-y i)
def valZero (A B : HSp D) (ν : Measure (Mx D B.rank A.rank)) (𝓖 : Set (Mx D B.rank A.rank)) (f : WO (dblSp A) B → ℂ) : ℂ :=
  ∫ y in 𝓖, f (lagr A B y) ∂ν
def swSection (A B : HSp D) (ν : Measure (Mx D B.rank A.rank)) (𝓖 : Set (Mx D B.rank A.rank))
    (ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (f : WO (dblSp A) B → ℂ) : GA D (dblSp A) → ℂ :=
  fun g => valZero A B ν 𝓖 (ω (g, 1) f)
end GlobalTheory.SiegelFormula
namespace GlobalTheory.Published
open GlobalTheory.SiegelFormula
def WeilSiegelFormulaUnitary : Prop :=
  ∀ (D : D7) (A B : HSp D) (m : Measure (GA D B)), m.IsHaarMeasure → 1 ≤ A.rank →
    (Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∨ A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank) →
    (∀ (d : ℕ) (ε : Module.Basis (Fin d) D.host.F D.host.E),
      ∃ ν : Seminorm ℂ (WeilM.schA D.host.F (Fin B.rank × Fin A.rank × Fin d)), IsContSeminorm ν ∧
        ∀ φ : WeilM.schA D.host.F (Fin B.rank × Fin A.rank × Fin d),
          absThetaInt B m (φ.1 ∘ coord ε) ≤ ENNReal.ofReal (ν φ)) ∧
    ∀ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle)
      (ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)),
      IsWeilDatumO ψ (dblSp A) B 1 χ ω → ∀ f, IsThetaFunO ψ (dblSp A) B f →
      (∀ g, Integrable (descend (GQ B) fun h => thetaKO ω g h f) (autMeasure B m)) ∧
      (2 * A.rank < B.rank → ∀ ν 𝓖, IsCovolOne (ratL B A) ν 𝓖 →
        LeftInv (siegelQ A) (swSection A B ν 𝓖 ω f) ∧ ∀ g, CosetConv (siegel A) (GQ (dblSp A)) (swSection A B ν 𝓖 ω f) g ∧
          cosetSum (siegel A) (GQ (dblSp A)) (swSection A B ν 𝓖 ω f) g = ⨍ q, descend (GQ B) (fun h => thetaKO ω g h f) q ∂autMeasure B m)
end GlobalTheory.Published
namespace GlobalTheory.SiegelFormula
variable {D : D7}
end GlobalTheory.SiegelFormula
end


