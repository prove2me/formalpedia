-- Prove2me | Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:35:03.371143+00:00
-- url     : https://prove2.me/theorems/6ea43e23-3ba6-5420-8d7c-8cfe6be50709
-- title:
--   Harmonic Polynomial Eq Zero Of Function
-- statement:
--   Definitions and structural lemmas for Harmonic Polynomial Eq Zero Of Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarmonicPolynomialEqZeroOfFunction.lean

import Mathlib
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ExportSeries.HarmInj
open GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
def sgnOf {D : D7} (m : ℕ) (p : D.what₂.Tau → ℕ) : D.what₂.Tau → Fin m → Bool := fun τ a => decide ((a : ℕ) < p τ)
section Eig
variable {R : Type} [CommRing R] [Algebra ℂ R] (φ : R →ₐ[ℂ] R) (h : Prop)
def Eig (x : R) : Prop := ∃ c : ℂ, φ x = c • x ∧ (h → c = 1)
variable {φ h}
end Eig
def revSign (k : ℕ) : ℂ := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℂ)
noncomputable def substRep (D : D7) (m n : ℕ) (p : D.what₂.Tau → ℕ) : GLR D n →* Module.End ℂ (PolF D m n) where
  toFun g := (fockSubst p g).toLinearMap
  map_one' := by rw [fockSubst_one]; rfl
  map_mul' g g' := by rw [fockSubst_mul]; rfl
end GlobalTheory.ExportSeries.HarmInj


