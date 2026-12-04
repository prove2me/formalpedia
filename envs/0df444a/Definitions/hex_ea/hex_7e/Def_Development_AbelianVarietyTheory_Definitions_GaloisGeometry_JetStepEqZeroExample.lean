-- Prove2me | Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:36:06.632288+00:00
-- url     : https://prove2.me/theorems/ea7e06fd-c847-5a9a-bccd-7726fabf4c48
-- title:
--   Jet Step Eq Zero Example
-- statement:
--   Definitions and structural lemmas for Jet Step Eq Zero Example, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/JetStepEqZeroExample.lean

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
section Exp
open MvPolynomial Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
variable {ι : Type} [Fintype ι] {a b : ℕ}
def expFn (r : ℂ) (ap : ι → Matrix (Fin a) (Fin b) ℂ) (z : VCx ι a b) : ℂ :=
  r * Complex.exp (∑ k : DVar ι a b, ap k.1 k.2.2 k.2.1 * z k.1 k.2.1 k.2.2)
def inclMat (K : Type) [Field K] (ι : Type) (a b : ℕ) : ι → Matrix (Fin a) (Fin b) K := fun _ α β => if (α : ℕ) = β then 1 else 0
end Exp
namespace ChSrc
open Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
variable {X : Fields} {R : Ranks} (σ : X.K →+* ℂ)
def exampleJetChain (hc : X.Tau → HCParam R) : ChSrc X R :=
  { toyExample hc with
    kk := fun i _ _ =>
      { k := fun _ _ => jetOp (trueWt hc i) (trueWt hc (i + 1)) (ptTable (inclMat X.K X.Tau _ _)) (nuEnd hc i)
        equiv := fun _ _ _ _ => rfl } }
def toyExpThetaFamily (hc : X.Tau → HCParam R) : (exampleJetChain hc).ThFam := fun _ _ _ => expFn Complex.I (inclMat ℂ X.Tau _ _)
end ChSrc
end GlobalTheory.GO


