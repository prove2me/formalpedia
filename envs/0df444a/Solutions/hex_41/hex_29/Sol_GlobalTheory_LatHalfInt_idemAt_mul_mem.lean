-- Prove2me | solution 1 for GlobalTheory.LatHalfInt.idemAt_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:09:51.699486+00:00
-- url     : https://prove2.me/submissions/3742f35a-d464-4889-9642-139a1a5c4bce

import Mathlib
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_78.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDenNotMemOfCountEqZero
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLattice
import Theorems.hex_14.hex_26.Thm_GlobalTheory_LatHalfInt_mul_int_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c9.hex_5c.Thm_GlobalTheory_exists_den_not_mem_of_count_eq_zero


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
open Classical
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LatHalfInt
variable {D : D7}
namespace GlobalTheory.LatHalfInt
theorem _root_.solution {e : AE D} {P : Pl D.host.E} (he : Formalism.L2.NTheta.IsIdemAt e P)
    (hP : FractionalIdeal.count D.host.E P D.host.AA = 0) {a : D.host.E} (ha : a ∈ D.host.AA) :
    finPart D (e * incA D a) ∈ intAE D := by
  obtain ⟨b, c, hc, hbc⟩ := GlobalTheory.exists_den_not_mem_of_count_eq_zero P D.host.AA hP ha
  have hc0 : c ≠ 0 := fun h => hc (h ▸ zero_mem _)
  have h1 : finPart D (e * incA D ((c : D.host.E))⁻¹) ∈ intAE D := by
    by_contra h
    exact hc ((he.2 c hc0).2 h)
  have hc' : (c : D.host.E) ≠ 0 := by exact_mod_cast hc0
  have e0 : a = ((c : D.host.E))⁻¹ * (b : D.host.E) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc']
    exact hbc
  have e1 : e * incA D a = e * incA D ((c : D.host.E))⁻¹ * incA D (b : D.host.E) := by
    rw [mul_assoc, ← map_mul, ← e0]
  rw [e1, RingHom.map_mul]
  exact mul_int_mem h1 b
end GlobalTheory.LatHalfInt
