-- Prove2me | Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:56.324806+00:00
-- url     : https://prove2.me/theorems/2b5c7a8d-15f4-5770-b708-8e6738448530
-- title:
--   Newform Lift Level
-- statement:
--   Definitions and structural lemmas for Newform Lift Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
def res (x : 𝔸f) : ZMod N :=
  if h : ∃ n : ℤ, x - (n : 𝔸f) ∈ levelIdeal N then ((h.choose : ℤ) : ZMod N) else 0
variable {N}
section Lift
variable (χ : DirichletCharacter ℂ N)
def eta (u : FiniteAdelicGL ℚ 2) : ℂ := (χ (res N ((u : Matrix (Fin 2) (Fin 2) 𝔸f) 1 1)))⁻¹
variable (N) in

def decU (g : AdelicGL ℚ 2) : FiniteAdelicGL ℚ 2 :=
  (decompGL_spec N g).2.choose_spec.choose
def Auto (A : GL (Fin 2) ℝ → ℂ) : Prop :=
  ∀ s ∈ Gamma0 N, ∀ h : GL (Fin 2) ℝ, 0 < h.det.val →
    A (Matrix.SpecialLinearGroup.mapGL ℝ s * h) = χ ((s 1 1 : ℤ) : ZMod N) * A h
def lift (A : GL (Fin 2) ℝ → ℂ) (g : AdelicGL ℚ 2) : ℂ := A (decompGL N g) * eta χ (decU N g)
variable {χ} {A : GL (Fin 2) ℝ → ℂ}
end Lift
section Cont
variable {χ : DirichletCharacter ℂ N} {A : GL (Fin 2) ℝ → ℂ}
end Cont
section Form
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} {a : ℕ → ℂ}
end Form
section Local
variable {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}
end Local
section Cen
def ofInf (x : (InfiniteAdeleRing ℚ)ˣ) : Jd := (IdeleGroup.prodEquiv ℚ).symm (x, 1)
end Cen
section Cen2
end Cen2
section Parity
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} {a : ℕ → ℂ}
end Parity
end GlobalTheory.CompanionTheory.RSLift
end


