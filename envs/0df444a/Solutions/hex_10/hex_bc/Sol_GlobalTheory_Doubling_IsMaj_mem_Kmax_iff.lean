-- Prove2me | solution 1 for GlobalTheory.Doubling.IsMaj.mem_Kmax_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:10.357053+00:00
-- url     : https://prove2.me/submissions/7eac6518-f9a6-44ed-9d60-bcbb0390d30c

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Theorems.hex_97.hex_49.Thm_GlobalTheory_Doubling_IsMaj_mem_stabArch_iff
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_AdelicU_mem_levelAll
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfFam D}
variable {V : HSp D} {a : GL (Fin V.rank) (AE D)}
namespace GlobalTheory.Doubling
namespace IsMaj
theorem _root_.solution (h : IsMaj V a) (hθ : IsInfFam θ) (g : GA D V) : g ∈ Kmax V a ↔
    g ∈ levelOpen D.sp.cm.sig V.gram (frameLat V) ∧
      ∀ τ, Commute (infMat D.sp.cm.sig V.gram (θ τ) g) (frameInv θ V a τ) := by
  refine (mem_levelAll (σ := D.sp.cm.sig) (J := V.gram) (L := frameLat V) (a := a) (g := g)).trans ?_
  refine and_congr (mem_levelOpen (σ := D.sp.cm.sig) (J := V.gram) (L := frameLat V) (g := g)).symm ?_
  exact (placeOf_bijective D).2.forall.trans (forall_congr' fun τ => h.mem_stabArch_iff hθ τ g)
end IsMaj
end GlobalTheory.Doubling
