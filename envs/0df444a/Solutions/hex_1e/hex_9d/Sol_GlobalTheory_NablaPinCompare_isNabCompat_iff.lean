-- Prove2me | solution 1 for GlobalTheory.NablaPinCompare.isNabCompat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:54:59.551368+00:00
-- url     : https://prove2.me/submissions/dc516881-681e-4c44-ace3-f34d42655636

import Mathlib
import Definitions.hex_da.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HarmonicChartValues
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_8d.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTie
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsNabNotIsNablaPin
import Theorems.hex_3a.hex_ff.Thm_GlobalTheory_NablaPinCompare_starRing_eq
import Theorems.hex_c8.hex_69.Thm_GlobalTheory_NablaPinCompare_computesNat_iff_extends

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
open GlobalTheory GlobalTheory.NablaPinCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames GlobalTheory.IndefiniteRowSideFullHecke.HarmonicChartValues GlobalTheory.GermSectionCompare
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
variable {Xo c}
namespace GlobalTheory.NablaPinCompare
theorem _root_.solution [st : StarRing (𝓞 E)] (nab : NabV Xo c) :
    IsNabCompat Xo c nab ↔
      (∀ a : 𝓞 E, star a = H.bar a) ∧ ∃ nab' : NabV Xo c, IsNablaPin Xo c nab' ∧ AgreeNat nab nab' := by
  refine and_congr_right fun hs => ?_
  obtain rfl := starRing_eq st hs
  constructor
  · intro h
    have h' : ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S),
        ∃ v', IsNablaAt y v' ∧ ∀ (k : ℕ) F α, nab y k F α = v' k F α := fun S _ _ y =>
      (computesNat_iff_extends fun k F α => nab y k F α).1 (@h S _ _ (ratAlg c S) y)
    choose v hv using h'
    exact ⟨fun y => v _ y, fun S _ _ y => (hv S y).1, fun S _ _ y => (hv S y).2⟩
  · rintro ⟨nab', h, ha⟩ S _ _ q y
    obtain rfl : q = ratAlg c S := Subsingleton.elim _ _
    exact (computesNat_iff_extends fun k F α => nab y k F α).2 ⟨_, h S y, ha S y⟩
end GlobalTheory.NablaPinCompare
