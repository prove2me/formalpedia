-- Prove2me | solution 1 for P2M_GlobalTheory_EigArith_prj_pair_zero__8005dc6cc82d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:36.021111+00:00
-- url     : https://prove2.me/submissions/bcb1f2b4-d788-4f02-b984-08f61b22a3d8

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_c7.hex_13.Thm_GlobalTheory_EigArith_prj_act
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {F : Type} [Field F] [CharZero F] {N : ℕ}
omit [IsGalois ℚ E]
namespace GlobalTheory.EigArith
theorem _root_.solution (A : 𝓞 E →+* Matrix (Fin N) (Fin N) F) (bar : 𝓞 E ≃+* 𝓞 E) (G : Matrix (Fin N) (Fin N) F)
    (hG : ∀ a, G * (A a)ᵀ = A (bar a) * G) (σ τ : E →+* F) (h : ¬ ∀ a : 𝓞 E, τ (a : E) = σ ((bar a : 𝓞 E) : E)) :
    prj A σ * G * (prj A τ)ᵀ = 0 := by
  obtain ⟨a, ha⟩ := not_forall.1 h
  have h1 : prj A σ * (G * (A a)ᵀ) * (prj A τ)ᵀ = prj A σ * (A (bar a) * G) * (prj A τ)ᵀ := by rw [hG]
  rw [← Matrix.mul_assoc _ (A _), prj_act, Matrix.mul_assoc _ (G * _), Matrix.mul_assoc G, ← Matrix.transpose_mul, prj_act,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 ha)
end GlobalTheory.EigArith
