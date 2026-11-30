-- Prove2me | solution 1 for GlobalTheory.HalfAdjLattice.idem_div_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:37:21.91791+00:00
-- url     : https://prove2.me/submissions/19056d6f-cbea-44c7-8490-81dab22600e6

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}
namespace GlobalTheory.HalfAdjLattice
theorem _root_.solution {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} (he : IsIdemSum e P) {n : ℕ}
    (hn : ∀ PP ∈ P, (n : 𝓞 D.host.E) ∉ PP.asIdeal) : finPart D (e * incA D (n : D.host.E)⁻¹) ∈ intAE D := by
  obtain ⟨⟨es, hes, rfl⟩, -⟩ := he
  rw [Finset.sum_mul, map_sum]
  refine AddSubgroup.sum_mem _ fun PP hPP => ?_
  have h0 : (n : 𝓞 D.host.E) ≠ 0 := fun h => hn PP hPP (h ▸ zero_mem _)
  have h1 := (hes PP hPP).2 n h0
  by_contra hc
  exact hn PP hPP (h1.2 hc)
end GlobalTheory.HalfAdjLattice
