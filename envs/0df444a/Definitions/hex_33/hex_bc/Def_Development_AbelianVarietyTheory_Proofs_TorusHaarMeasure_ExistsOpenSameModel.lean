-- Prove2me | Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:08:46.072479+00:00
-- url     : https://prove2.me/theorems/33bc0a8e-9e79-5079-9529-006abb2f793f
-- title:
--   Exists Open Same Model
-- statement:
--   Definitions and structural lemmas for Exists Open Same Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsOpenSameModel.lean

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_ad.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousOnHolomorphicFramedFamily
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsHolomorphicFamily
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponent
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IdemMulMemCusp
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FnFGFnTrdeg
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompModel
section Free
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm GlobalTheory.Reg
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def CarriesGeneric (U : Formalism.L2.PjFree.Unf Xo c σ r) (h : GenFrEx Xo c) (k : U.Comp) (Z : Comp Xo c) : Prop :=
  ∃ (P : Om Z →ₐ[c.F] CAt σ) (w : FrPt Xo c (CAt σ)) (x : (U.X k).dom) (t : Ix Dw → (CAt σ)ˣ),
    FrMap P (genFr h Z) w ∧ FrBor t (U.un k x) w
def algOf {Z : Comp Xo c} (P : Om Z →+* ℂ) (hP : P ∈ T0.PT (Ω := Om Z) σ) : Om Z →ₐ[c.F] CAt σ :=
  { (show Om Z →+* CAt σ from P) with commutes' := fun a => RingHom.congr_fun hP a }
end Free
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
end GlobalTheory.CompModel


