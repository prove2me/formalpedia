-- Prove2me | solution 1 for GlobalTheory.CharPair.isCharacter_uncurry_logarithm_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:00:53.2499+00:00
-- url     : https://prove2.me/submissions/d3d9d389-5faa-4798-8dd3-4a3459580d12

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairData
import Definitions.hex_c0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspaceStatement
import Definitions.hex_38.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvExpLinearPartIntegralCharMemIntegralGermStatement
import Definitions.hex_97.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterBoundPairsOfPlacesIntegralChart
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_5b.hex_47.Thm_GlobalTheory_RowLawPair_formalAdd_eq_law
import Theorems.hex_d1.hex_6e.Thm_GlobalTheory_RowLawPair_subst_oneVarGerm_eq_substPointsPowerSeries
import Theorems.hex_58.hex_2a.Thm_GlobalTheory_RowLawPair_zc_gp
import Theorems.hex_5e.hex_32.Thm_GlobalTheory_RowLawSquare_zc_gp
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_RowLawSquare_zc_law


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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CharPair
namespace GlobalTheory.CharPair
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
    (Y : FBChart C V O dd) {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] (p : PairData Y d I) {f : PS C 1 dd}
    (hf : ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.IsCh Y.B.G.F f) :
    MvPowerSeries.subst (addP (Y.raw p) (gp C (Fin dd) (0 : Fin 2)) (gp C (Fin dd) 1)) (un1 f) =
      MvPowerSeries.subst (gp C (Fin dd) (0 : Fin 2)) (un1 f) * MvPowerSeries.subst (gp C (Fin dd) (1 : Fin 2)) (un1 f) := by
  rw [RowLawPair.formalAdd_eq_law Y p (RowLawPair.zc_gp 0) (RowLawPair.zc_gp 1),
    RowLawPair.subst_oneVarGerm_eq_substPointsPowerSeries (RowLawSquare.zc_law Y (RowLawPair.zc_gp 0) (RowLawPair.zc_gp 1)),
    RowLawPair.subst_oneVarGerm_eq_substPointsPowerSeries (RowLawPair.zc_gp 0), RowLawPair.subst_oneVarGerm_eq_substPointsPowerSeries (RowLawPair.zc_gp 1)]
  exact hf.2
end GlobalTheory.CharPair
