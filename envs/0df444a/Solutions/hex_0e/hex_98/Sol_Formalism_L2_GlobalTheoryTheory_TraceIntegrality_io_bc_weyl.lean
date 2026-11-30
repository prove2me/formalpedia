-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_bc_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:50:58.7014+00:00
-- url     : https://prove2.me/submissions/840be059-060a-46fd-9c46-8e71a8ca22e4

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_8b.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_weyl_gen
import Theorems.hex_d2.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_xiB
import Theorems.hex_cf.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_smul_gen
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {R S : Type} [CommRing R] [IsDomain R] [Infinite R] [CommRing S] [IsDomain S] [Infinite S]
    (φ : R →+* S) {n : ℕ} (lam σ : Fin n → ℕ) (hσ : Antitone σ)
    (ioR : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hR2 : RowNat R σ ioR)
    (hR3 : HwVal R lam σ ioR)
    (ioS : ↥(dualWeyl S n n σ) →ₗ[S] MvPolynomial (Fin (n + 1) × Fin n) S) (hS2 : RowNat S σ ioS)
    (hS3 : HwVal S lam σ ioS)
    (y : MvPolynomial (Fin n × Fin n) R) (hy : y ∈ weyl R n n le_rfl σ) :
    ∀ (h1 : y ∈ dualWeyl R n n σ) (h2 : map φ y ∈ dualWeyl S n n σ), ioS ⟨_, h2⟩ = map φ (ioR ⟨y, h1⟩) := by
  have hle := Formalism.GradedWeylDivisibility.weylLeDual R n n le_rfl σ hσ
  have hmp : ∀ x, x ∈ dualWeyl R n n σ → map φ x ∈ dualWeyl S n n σ :=
    fun x hx => Formalism.GradedWeylDivisibility.dualWeylMap R S φ n n σ x hx
  unfold weyl at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    intro h1 h2
    have h2' : applyWord S w (hw S le_rfl σ) ∈ dualWeyl S n n σ := by
      rw [← lclosedeq_hw_map φ, lclosedeq_applyWord_map]
      exact h2
    have e : (⟨_, h2⟩ : ↥(dualWeyl S n n σ)) = ⟨_, h2'⟩ := by
      apply Subtype.ext
      show map φ (applyWord R w (hw R le_rfl σ)) = applyWord S w (hw S le_rfl σ)
      rw [← lclosedeq_hw_map φ, lclosedeq_applyWord_map]
    rw [e, io_weyl_gen S lam σ hσ ioS hS2 hS3 w h2']
    have e1 := io_weyl_gen R lam σ hσ ioR hR2 hR3 w h1
    rw [e1, map_smul_gen, ← lclosedeq_applyWord_map, map_xiB, map_intCast]
  | zero =>
    intro h1 h2
    have e1 : (⟨_, h1⟩ : ↥(dualWeyl R n n σ)) = 0 := rfl
    have e2 : (⟨_, h2⟩ : ↥(dualWeyl S n n σ)) = 0 := Subtype.ext (map_zero _)
    rw [e1, e2, map_zero, map_zero, map_zero]
  | add x y hx hy ihx ihy =>
    intro h1 h2
    have hx1 := hle hx
    have hy1 := hle hy
    have e1 : (⟨_, h1⟩ : ↥(dualWeyl R n n σ)) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    have e2 : (⟨_, h2⟩ : ↥(dualWeyl S n n σ)) = ⟨_, hmp x hx1⟩ + ⟨_, hmp y hy1⟩ := Subtype.ext (map_add _ _ _)
    rw [e1, e2, map_add, map_add, map_add, ihx hx1 (hmp x hx1), ihy hy1 (hmp y hy1)]
  | smul c x hx ihx =>
    intro h1 h2
    have hx1 := hle hx
    have e1 : (⟨_, h1⟩ : ↥(dualWeyl R n n σ)) = c • ⟨x, hx1⟩ := rfl
    have e2 : (⟨_, h2⟩ : ↥(dualWeyl S n n σ)) = φ c • ⟨_, hmp x hx1⟩ := Subtype.ext (map_smul_gen φ c x)
    rw [e1, e2, map_smul, map_smul, map_smul_gen, ihx hx1 (hmp x hx1)]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
