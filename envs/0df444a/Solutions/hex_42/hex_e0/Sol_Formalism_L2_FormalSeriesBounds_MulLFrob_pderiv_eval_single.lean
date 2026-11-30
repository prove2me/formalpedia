-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.pderiv_eval_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:13:16.151055+00:00
-- url     : https://prove2.me/submissions/33aecac9-df86-4fbc-aacd-6b2cba01ba7b

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {n : ℕ} {P : Pt C n dd} (hP : ∀ j, constantCoeff (P j) = 0) (f : PS C 1 dd)
    (q : Fin n × Fin dd) :
    pderiv C q (ev ![P] f) = ∑ j, ev ![P] (pderiv C ((0 : Fin 1), j) f) * pderiv C q (P j) := by
  unfold ev
  rw [Formalism.G.LogCR.pderiv_subst (a := fun p : Fin 1 × Fin dd => (![P] : Fin 1 → Pt C n dd) p.1 p.2)
    (fun p => by obtain ⟨k, j⟩ := p; fin_cases k; exact hP j) f q, Fintype.sum_prod_type, Fin.sum_univ_one]
  rfl
end Formalism.L2.FormalSeriesBounds.MulLFrob
