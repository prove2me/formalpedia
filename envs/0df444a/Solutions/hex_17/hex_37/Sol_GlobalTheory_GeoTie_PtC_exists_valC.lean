-- Prove2me | solution 1 for GlobalTheory.GeoTie.PtC.exists_valC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:42:29.029511+00:00
-- url     : https://prove2.me/submissions/affb8c87-09e4-400c-86a7-2399eea0fcff

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeFr
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EvLawsGenFrNonemptyComp
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndComp
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Theorems.hex_11.hex_95.Thm_GlobalTheory_GeoTie_norm_wchar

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
open GlobalTheory GlobalTheory.GeoTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l) {p : ℕ} [Fact p.Prime] (φ : c.F →+* ℂ_[p])
variable {Xo c φ}
namespace GlobalTheory.GeoTie
namespace PtC
theorem _root_.solution (z : PtC Xo c φ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) :
    ∃ (T : CDVR) (io : c.F →+* T.Fr) (k : T.Fr →+* ℂ_[p]) (_ : IsReading φ T io k) (y : IntFr Xo c T io) (u : ℂ_[p]),
      y.IsAlg ∧ ‖u‖ = 1 ∧ ∀ f ∈ sec Xo c a n, valC z.1 f = u * k (evI y f) := by
  obtain ⟨T, io, k, h, y, u, hy, hu, hz⟩ := z.2
  exact ⟨T, io, k, h, y, _, hy, norm_wchar hu _, fun f hf => hz.valC hf⟩
end PtC
end GlobalTheory.GeoTie
