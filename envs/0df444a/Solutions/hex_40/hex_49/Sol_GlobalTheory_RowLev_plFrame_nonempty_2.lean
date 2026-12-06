-- Prove2me | solution 2 for GlobalTheory.RowLev.plFrame_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:37.290626+00:00
-- url     : https://prove2.me/submissions/95298469-fe80-40c1-a3cb-8a8902afd136

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_22.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddEquivOfCard
import Theorems.hex_35.hex_a1.Thm_GlobalTheory_RowLev_exists_coords_of_card
import Theorems.hex_31.hex_ea.Thm_GlobalTheory_RowLev_Inhab_exists_reduction
import Theorems.hex_a2.hex_50.Thm_GlobalTheory_RowLev_Inhab_ker_eq_extId
import Theorems.hex_99.hex_29.Thm_GlobalTheory_T_card_lattice_quot_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
open GlobalTheory GlobalTheory.RowLev
namespace GlobalTheory.RowLev
theorem _root_.solution : ∀ (I : AutInst) (N p : ℕ) (w : HeightOneSpectrum (𝓞 I.E)), I.n = N → p.Prime → Ideal.absNorm w.asIdeal = p → Nonempty (PlFrame I N p w) ∧ ∀ (fr : PlFrame I N p w) (y : I.Lf), fr.c y = 0 ↔ (y : Fin I.n → (I.E ⊗[I.F] Af I.F)) ∈ extId I w.asIdeal • I.Lf := by
  intro I N p w hN hp hw
  refine ⟨?_, fun fr y => fr.c_ker y⟩
  obtain ⟨r, hr⟩ := Inhab.exists_reduction (F := I.F) p hp w hw
  have hk := Inhab.ker_eq_extId hp.ne_zero r hr
  have hc := GlobalTheory.T.card_lattice_quot_prime I p w hp hw
  subst hN
  rw [← hk] at hc
  obtain ⟨c, h1, h2⟩ := exists_coords_of_card hp r hc
  refine ⟨⟨r, fun a _ => hr a, c, h1, fun y => ?_⟩⟩
  rw [h2, hk]
  exact Submodule.mem_smul_top_iff _ _ y
end GlobalTheory.RowLev
