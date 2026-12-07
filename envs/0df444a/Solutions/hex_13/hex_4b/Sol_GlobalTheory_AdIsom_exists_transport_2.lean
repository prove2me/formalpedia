-- Prove2me | solution 2 for GlobalTheory.AdIsom.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:23.447854+00:00
-- url     : https://prove2.me/submissions/610df2cd-23f8-4a2e-b2ff-4477dc29a4d8

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_46.hex_b2.Thm_GlobalTheory_AdIsom_transport_gen
import Theorems.hex_a3.hex_d1.Thm_GlobalTheory_AdIsom_mul_smul_gen
import Theorems.hex_8e.hex_9e.Thm_P2M_GlobalTheory_AdIsom_exists_orth_basis__904eeedf4bc2
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_46.hex_da.Thm_GlobalTheory_AdIsom_mem_hat_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution (W Y : HSp D) (hr : W.rank = Y.rank) (L : Lat W) (Λ : Lat Y) (hL : IsSelfDualC W L)
    (hΛ : IsSelfDualC Y Λ) (S : Finset (Pl D.host.E)) (hS : IndefiniteRowSideFullHecke.FlatSpaceComponents.IsSplitSet S) (n : ℕ)
    (be : Pl D.host.E → Matrix (Fin W.rank) (Fin n) (EAf D)) (be' : Pl D.host.E → Matrix (Fin Y.rank) (Fin n) (EAf D))
    (h : ∀ w ∈ S, IsBasisAt W w L (be w)) (h' : ∀ w ∈ S, IsBasisAt Y w Λ (be' w)) :
    ∃ x, IsTransport W Y L Λ S be be' x := by
  obtain ⟨β, rfl, h1, h2⟩ := exists_orth_basis' hL hS be h
  obtain ⟨β', rfl, h1', h2'⟩ := exists_orth_basis' hΛ hS be' h'
  obtain ⟨x, a1, a2, a3, a4⟩ := transport_gen (OA D) (cjA D) hr n _ _ β β' h1 h1'
  refine ⟨x, ⟨a1, a2⟩, fun a => by rw [mem_hat_lat, mem_hat_lat, a3], fun w hw => ?_⟩
  rw [← h2 w hw, ← h2' w hw, mul_smul_gen, a4]
end GlobalTheory.AdIsom
