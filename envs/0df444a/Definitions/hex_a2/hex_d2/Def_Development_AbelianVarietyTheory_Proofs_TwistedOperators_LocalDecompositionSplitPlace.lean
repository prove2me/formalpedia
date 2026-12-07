-- Prove2me | Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T20:57:23.403201+00:00
-- url     : https://prove2.me/theorems/a2d250d3-ecef-5ebe-bf9c-7aecb772a63d
-- title:
--   Local Decomposition Split Place
-- statement:
--   Definitions and structural lemmas for Local Decomposition Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalDecompositionSplitPlace.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_f2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabiliserSplitPlace
import Theorems.hex_da.hex_24.Thm_GlobalTheory_AdelicU_matHom_apply
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one


set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.IwSplitFrame
section Frame
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
def cols {r : ℕ} (x : Fin r → V.V) : Matrix (Fin V.rank) (Fin r) D.host.E := Matrix.of fun k i => V.frame.repr (x i) k
end Frame
section Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
theorem mat_mul (g h : GLoc σ J v) : (HA.mat (F := F) (Fv F v) σ J (g * h)).1 =
    (HA.mat (F := F) (Fv F v) σ J g).1 * (HA.mat (F := F) (Fv F v) σ J h).1 := by
  rw [← GlobalTheory.AdelicU.matHom_apply, ← GlobalTheory.AdelicU.matHom_apply, ← GlobalTheory.AdelicU.matHom_apply, map_mul, Units.val_mul]
theorem mat_one : (HA.mat (F := F) (Fv F v) σ J 1).1 = 1 := by
  rw [← GlobalTheory.AdelicU.matHom_apply, map_one, Units.val_one]
def keepGrp (j : Matrix (Fin n) (Fin r) (Fv F v ⊗[F] E)) : Subgroup (GLoc σ J v) where
  carrier := {q | ∃ β : GL (Fin r) (Fv F v ⊗[F] E), (HA.mat (F := F) (Fv F v) σ J q).1 * j = j * β.1}
  mul_mem' := by
    rintro a b ⟨β, hβ⟩ ⟨β', hβ'⟩
    refine ⟨β * β', ?_⟩
    rw [mat_mul, Matrix.mul_assoc, hβ', ← Matrix.mul_assoc, hβ, Units.val_mul, Matrix.mul_assoc]
  one_mem' := ⟨1, by rw [mat_one, Matrix.one_mul, Units.val_one, Matrix.mul_one]⟩
  inv_mem' := by
    rintro a ⟨β, hβ⟩
    refine ⟨β⁻¹, ?_⟩
    have h1 : (HA.mat (F := F) (Fv F v) σ J a⁻¹).1 * (HA.mat (F := F) (Fv F v) σ J a).1 = 1 := by
      rw [← mat_mul, inv_mul_cancel, mat_one]
    calc (HA.mat (F := F) (Fv F v) σ J a⁻¹).1 * j
        = (HA.mat (F := F) (Fv F v) σ J a⁻¹).1 * (j * β.1) * (β⁻¹).1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc j, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = j * (β⁻¹).1 := by rw [← hβ, ← Matrix.mul_assoc, h1, Matrix.one_mul]
end Local
end GlobalTheory.IwSplitFrame


