-- Prove2me | solution 1 for GlobalTheory.UChart.SepBModel.torus_mem_of_sepAtB_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:59:29.447151+00:00
-- url     : https://prove2.me/submissions/76c0b4c1-1942-49e9-82c8-86a21a6d6544

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Theorems.hex_06.hex_2f.Thm_GlobalTheory_UChart_SepBModel_fromBase_tate_rat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChart GlobalTheory.UChart.SepBModel
open InhTate
namespace GlobalTheory.UChart.SepBModel
theorem _root_.solution (x : ℤ → ℤ → ℚˣ) {m N : ℕ} (s : Fin m ⊕ Fin N → InhTate.R) {K : Type} [Field K] [CharZero K]
    (ev : InhTate.R →+* K) (k₀ : Subfield K)
    (h : SepAtB tatePre (tGens fun a b => Units.map (algebraMap ℚ InhTate.R).toMonoidHom (x a b)) s ev k₀) (i : Fin N) :
    ev (s (.inr i)) ∈ k₀ :=
  h.2.2 ℚ _ (fromBase_tate_rat x) (fun a => by
    rw [← RingHom.comp_apply, eq_ratCast]; exact SubfieldClass.ratCast_mem k₀ a) i
end GlobalTheory.UChart.SepBModel
