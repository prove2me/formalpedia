-- Prove2me | Definitions.hex_46.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalHaarMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalHaarMeasure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:55.758397+00:00
-- url     : https://prove2.me/theorems/463b19a6-2e15-529b-babf-8d02bf71f25f
-- title:
--   Orthogonal Haar Measure
-- statement:
--   Definitions and structural lemmas for Orthogonal Haar Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrthogonalHaarMeasure.lean

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2Factorization.Abs
def fp (a : Jd) : (Ad3.R.Af)ˣ := (IdeleGroup.prodEquiv ℚ a).2
def rho : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
def orthogonalHaarMeasure : Measure (GL (Fin 2) ℝ) :=
  ENNReal.ofReal (4 * Real.pi)⁻¹ •
    (Measure.map (fun θ => GL2LocalData.kR θ false) rho + Measure.map (fun θ => GL2LocalData.kR θ true) rho)
def mKv (v : Pl) : Measure (GL (Fin 2) (Qv v)) :=
  (LFS.hG (GP.psiF v) (GL2LocalData.K2 (Qv v)))⁻¹ • (LFS.hG (GP.psiF v)).restrict (GL2LocalData.K2 (Qv v))
abbrev m2 (v : Pl) : Measure ((Qv v)ˣ × (Qv v)ˣ) := (multHaar (Qv v)).prod (multHaar (Qv v))
def Lv (v : Pl) (f : (Qv v)ˣ × (Qv v)ˣ × GL (Fin 2) (Qv v) → ℂ) (k : GL (Fin 2) (Qv v)) : ℂ :=
  ∫ b, ∫ a, f (a, b, k) ∂multHaar (Qv v) ∂multHaar (Qv v)
def Ar (R : ℝˣ → ℝˣ → GL (Fin 2) ℝ → ℂ) (r : GL (Fin 2) ℝ) : ℂ := ∫ b, ∫ a, R a b r ∂mulR ∂mulR
def UI (v : Pl) (Ψ : (Qv v)ˣ × (Qv v)ˣ → ℂ) : Prop :=
  ∀ a b u u' : (Qv v)ˣ, ord (u : Qv v) = 0 → ord (u' : Qv v) = 0 → Ψ (a * u, b * u') = Ψ (a, b)
def vals (v : Pl) (Ψ : (Qv v)ˣ × (Qv v)ˣ → ℂ) (p : ℤ × ℤ) : ℂ :=
  Ψ (unifUnit (Qv v) ^ p.1, unifUnit (Qv v) ^ p.2)
end GlobalTheory.CompanionTheory.GL2Factorization.Abs


