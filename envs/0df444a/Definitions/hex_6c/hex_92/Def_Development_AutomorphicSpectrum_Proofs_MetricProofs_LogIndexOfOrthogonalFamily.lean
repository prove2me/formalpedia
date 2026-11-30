-- Prove2me | Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:18.543152+00:00
-- url     : https://prove2.me/theorems/6c9240ac-caa7-452e-8354-2a20a7701d6e
-- title:
--   Log Index Of Orthogonal Family
-- statement:
--   Definitions and structural lemmas for Log Index Of Orthogonal Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogIndexOfOrthogonalFamily.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Theorems.hex_7f.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_rho_mul_eigProj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
theorem rho_eigProj (ρ : 𝓞 E →+* Module.End L V) (t : E →+* L) (o : 𝓞 E) (y : V) :
    ρ o (HT.eigProj ρ t y) = t (o : E) • HT.eigProj ρ t y := by
  have := congrArg (fun T : Module.End L V => T y) (HT.ProjEig.rho_mul_eigProj ρ t o)
  simpa using this
variable [Fintype (E →+* L)]
def theta (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) :
    ((E →+* L) → Fin r → L) →ₗ[L] V where
  toFun z := ∑ t, ∑ a, z t a • HT.eigProj ρ t (v a)
  map_add' z z' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
def emb {r : ℕ} : (Fin r → E) →+ ((E →+* L) → Fin r → L) where
  toFun x t a := t (x a)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
def psi (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) : (Fin r → E) →+ V :=
  (theta ρ v).toAddMonoidHom.comp emb
theorem psi_apply (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) (x : Fin r → E) :
    psi ρ v x = ∑ t, ∑ a, t (x a) • HT.eigProj ρ t (v a) := rfl
theorem psi_smul (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) (o : 𝓞 E) (x : Fin r → E) :
    psi ρ v (o • x) = ρ o (psi ρ v x) := by
  simp only [psi_apply, map_sum, map_smul, rho_eigProj, Pi.smul_apply, smul_smul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Algebra.smul_def, map_mul, mul_comm]
variable [CharZero L]
def lat (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) (I : AddSubgroup V)
    (hst : ∀ a, ∀ x ∈ I, ρ a x ∈ I) : Submodule (𝓞 E) (Fin r → E) where
  carrier := {x | psi ρ v x ∈ I}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact I.add_mem hx hy
  zero_mem' := by simp [I.zero_mem]
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq, psi_smul] at *
    exact hst c _ hx
section Index
variable [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
def thetaO (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) :
    ((E →+* L) → Fin r → L) →ₗ[𝓞 L] V := (theta ρ v).restrictScalars (𝓞 L)
open Classical in

def phi (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) (t : E →+* L) :
    (Fin r → L) →ₗ[𝓞 L] V :=
  (thetaO ρ v).comp (LinearMap.single (𝓞 L) (fun _ : E →+* L => Fin r → L) t)
end Index
section Final
variable [NumberField L] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
end Final
end TorPart
end GlobalTheory.CompanionTheory.Ar.Cusp


