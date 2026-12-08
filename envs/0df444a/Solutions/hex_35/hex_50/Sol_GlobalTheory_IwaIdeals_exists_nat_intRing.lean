-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.exists_nat_intRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:02:44.122641+00:00
-- url     : https://prove2.me/submissions/b430888f-49f0-4a35-afbf-b1e6e97526fa

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Theorems.hex_7a.hex_70.Thm_GlobalTheory_IwaIdeals_incA_mem_intRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}
namespace GlobalTheory.IwaIdeals
theorem _root_.solution {ι : Type} [Fintype ι] (z : ι → D.host.E) :
    ∃ K : ℕ, 0 < K ∧ ∀ j, (K : AE D) * incA D (z j) ∈ GlobalTheory.RamLine.intRing D := by
  classical
  choose N hN hz using fun j => GlobalTheory.AdIdem.exists_nat_mul_integral D.host.E (z j)
  refine ⟨∏ j, N j, Finset.prod_pos fun j _ => hN j, fun j => ?_⟩
  obtain ⟨c, hc⟩ : N j ∣ ∏ j, N j := Finset.dvd_prod_of_mem N (Finset.mem_univ j)
  obtain ⟨o, ho⟩ := hz j
  have h1 : (N j : AE D) * incA D (z j) = incA D (o : D.host.E) := by
    rw [show (o : D.host.E) = algebraMap _ D.host.E o from rfl, ho, map_mul, map_natCast]
  rw [hc, Nat.cast_mul, mul_comm ((N j : ℕ) : AE D), mul_assoc, h1]
  exact mul_mem (natCast_mem _ c) (incA_mem_intRing o)
end GlobalTheory.IwaIdeals
