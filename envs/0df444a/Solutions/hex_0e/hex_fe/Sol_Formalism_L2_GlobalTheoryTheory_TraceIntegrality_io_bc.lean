-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:01:03.128044+00:00
-- url     : https://prove2.me/submissions/a4a0fcea-21d6-4584-971c-dbe24f5c3e0c

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Theorems.hex_cf.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_smul_gen
import Theorems.hex_0e.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_bc_weyl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap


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
    (φ : R →+* S) (hφ : Function.Injective φ) {n : ℕ} (lam σ : Fin n → ℕ) (hσ : Antitone σ)
    (ioR : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hR2 : RowNat R σ ioR)
    (hR3 : HwVal R lam σ ioR)
    (ioS : ↥(dualWeyl S n n σ) →ₗ[S] MvPolynomial (Fin (n + 1) × Fin n) S) (hS2 : RowNat S σ ioS)
    (hS3 : HwVal S lam σ ioS)
    (q : MvPolynomial (Fin n × Fin n) R) (N : R) (hN : N ≠ 0) (hq : N • q ∈ weyl R n n le_rfl σ)
    (h1 : q ∈ dualWeyl R n n σ) (h2 : map φ q ∈ dualWeyl S n n σ) : ioS ⟨_, h2⟩ = map φ (ioR ⟨q, h1⟩) := by
  have h1' : N • q ∈ dualWeyl R n n σ := Submodule.smul_mem _ _ h1
  have h2' : map φ (N • q) ∈ dualWeyl S n n σ := Formalism.GradedWeylDivisibility.dualWeylMap R S φ n n σ _ h1'
  have key := io_bc_weyl φ lam σ hσ ioR hR2 hR3 ioS hS2 hS3 (N • q) hq h1' h2'
  have e1 : (⟨_, h1'⟩ : ↥(dualWeyl R n n σ)) = N • ⟨q, h1⟩ := rfl
  have e2 : (⟨_, h2'⟩ : ↥(dualWeyl S n n σ)) = φ N • ⟨_, h2⟩ := Subtype.ext (map_smul_gen φ N q)
  rw [e1, e2, map_smul, map_smul, map_smul_gen, smul_eq_C_mul, smul_eq_C_mul] at key
  have hC : (C (φ N) : MvPolynomial (Fin (n + 1) × Fin n) S) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact fun h => hN (hφ (by rw [h, map_zero]))
  exact mul_left_cancel₀ hC key
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
