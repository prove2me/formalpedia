-- Prove2me | Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:14:47.895062+00:00
-- url     : https://prove2.me/theorems/1eb7ed2b-44d4-5f81-b0e6-dbcd84273dc8
-- title:
--   Finite Part Types
-- statement:
--   Definitions and structural lemmas for Finite Part Types, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/FinitePartTypes.lean

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def kFin {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Submodule ℂ H :=
  sSup {W | FiniteDimensional ℂ W ∧ IsKStableOn ε σ W}
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau)
structure IsGKMap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin V.rank → Bool)
    (σ : Matrix (Fin V.rank) (Fin V.rank) ℂ → (H →L[ℂ] H)) (P : Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (T : kFin ε σ →ₗ[ℂ] (GA D V → ℂ)) : Prop where

  aut : ∀ v, IsAutFunSm θ V (T v)

  mapK : ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), P * g * P⁻¹ ∈ Formalism.REAL.Kset ε →
    ∀ v w : kFin ε σ, (w : H) = σ (P * g * P⁻¹) v → T w = rTr V (atTau θ V τ g) (T v)

  mapLie : ∀ X ∈ lieAt V τ, ∀ v w : kFin ε σ,
    HasDerivAt (fun t : ℝ => σ (P * NormedSpace.exp (t • X) * P⁻¹) (v : H)) (w : H) 0 →
      T w = Rder θ V τ X (T v)
def finPartOfType (S : SPar) : Submodule ℂ (GA D V → ℂ) :=
  sSup {W | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (σ : Matrix (Fin V.rank) (Fin V.rank) ℂ → (H →L[ℂ] H)) (lam : Fin V.rank → ℝ) (ε : Fin V.rank → Bool)
    (P : Matrix (Fin V.rank) (Fin V.rank) ℂ) (T : kFin ε σ →ₗ[ℂ] (GA D V → ℂ)),
    IsEnum S lam ε ∧ Formalism.QuantumDeterminants.IsHCParam lam ∧ IsDS ε lam σ ∧ IsUnit P ∧
      Pᴴ * Formalism.REAL.Jm ε * P = gramAt D V τ ∧ IsGKMap θ V τ ε σ P T ∧ W = LinearMap.range T}
def HasTypeAt (S : SPar) (φ : GA D V → ℂ) : Prop :=
  ∀ C : Set (GA D V), IsCompact C → ∀ δ : ℝ, 0 < δ →
    ∃ ψ ∈ finPartOfType θ V τ S, ∀ x ∈ C, ‖φ x - ψ x‖ < δ
def IsCompatibleThetaType {X : ThetaX D} (T : ThetaTied D X) : Prop :=
  AllSome (IsInfFam (D := D)) fun θ => ∀ V : HSp D, V.SigOK → ∀ (S : D.what₂.Tau → SPar) (F : X.AF V),
    F ∈ X.typ V S ↔ ∀ τ, HasTypeAt θ V τ (S τ) (T.ev V F)
theorem HasTypeAt.of_mem {S : SPar} {φ : GA D V → ℂ} (h : φ ∈ finPartOfType θ V τ S) : HasTypeAt θ V τ S φ :=
  fun _ _ δ hδ => ⟨φ, h, fun x _ => by simpa using hδ⟩
def typeSub (S : SPar) : Submodule ℂ (GA D V → ℂ) where
  carrier := {φ | HasTypeAt θ V τ S φ}
  zero_mem' := HasTypeAt.of_mem θ V τ (Submodule.zero_mem _)
  add_mem' := by
    intro a b ha hb C hC δ hδ
    obtain ⟨ψ, hψ, h1⟩ := ha C hC (δ / 2) (by linarith)
    obtain ⟨ψ', hψ', h2⟩ := hb C hC (δ / 2) (by linarith)
    refine ⟨ψ + ψ', Submodule.add_mem _ hψ hψ', fun x hx => ?_⟩
    have e : (a + b) x - (ψ + ψ') x = (a x - ψ x) + (b x - ψ' x) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    have := norm_add_le (a x - ψ x) (b x - ψ' x)
    linarith [h1 x hx, h2 x hx]
  smul_mem' := by
    intro c a ha C hC δ hδ
    have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨ψ, hψ, h1⟩ := ha C hC (δ / (‖c‖ + 1)) (div_pos hδ hc)
    refine ⟨c • ψ, Submodule.smul_mem _ c hψ, fun x hx => ?_⟩
    have e : (c • a) x - (c • ψ) x = c * (a x - ψ x) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul]
    have h2 := (lt_div_iff₀ hc).1 (h1 x hx)
    nlinarith [norm_nonneg c, norm_nonneg (a x - ψ x)]
end GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes
end


