-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfLinear.adj_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:14:25.94046+00:00
-- url     : https://prove2.me/submissions/87051396-70c3-4d9e-b7de-5c6cda59f594

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Theorems.hex_4a.hex_99.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_const_of_lim
import Theorems.hex_49.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_endomorphism_limit_integral
import Theorems.hex_89.hex_60.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_of_endomorphism_limit
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfLinear
theorem _root_.solution (hAdj : ALinAdjSt) (Y : FBChart C V O dd) (s : ℕ → O) (h1 : ActCv Y s)
    (h2 : ActCv Y (fun n => star (s n))) :
    ∃ e eb : Pt C 1 dd,
      (∀ (N : ℕ) i μ, ∃ n0 : ℕ, ∀ n ≥ n0,
        V.Ge N (MvPowerSeries.coeff μ (e i) - MvPowerSeries.coeff μ (Y.B.A.act (s n) i))) ∧
      (∀ (N : ℕ) i μ, ∃ n0 : ℕ, ∀ n ≥ n0,
        V.Ge N (MvPowerSeries.coeff μ (eb i) - MvPowerSeries.coeff μ (Y.B.A.act (star (s n)) i))) ∧
      (∀ i, IntS V (eb i)) ∧
      ∀ u : Fin dd → C, (∀ i, V.Ge 0 (u i)) → Y.FirstVanishingAt u → ∀ v : Fin dd → C, (∀ i, V.Ge 0 (v i)) →
        V.MM (Y.aLin (linAct e u) v - Y.aLin u (linAct eb v)) := by
  obtain ⟨e, eb, hi, hib, he, heb, hhom, hexp⟩ := endomorphism_limit_integral Y s h1 h2
  refine ⟨e, eb, he, heb, hib, ?_⟩
  exact hAdj C V O dd Y e eb hi hib (const_of_lim Y (tends_of_endomorphism_limit Y he))
    (const_of_lim Y (a := fun n => star (s n)) (tends_of_endomorphism_limit Y (a := fun n => star (s n)) heb)) hhom hexp
end Formalism.L2.FormalSeriesBounds.SelfLinear
