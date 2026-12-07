-- Prove2me | solution 1 for GlobalTheory.CompHS.specializes_ptY_genFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:53.750612+00:00
-- url     : https://prove2.me/submissions/812c601e-e2c7-40d1-9836-8682f78126db

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_38.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageIdealEqConeIdealOfGeneric
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_f6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AsIdealSpMapClosedPoint
import Theorems.hex_96.hex_56.Thm_GlobalTheory_CompHS_asIdeal_spMap_closedPoint
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Adelic_ptOf_comp
import Theorems.hex_52.hex_84.Thm_GlobalTheory_Adelic_ptOf_resPt
import Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Adelic_valR_ne_zero_iff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9e.hex_7e.Thm_GlobalTheory_FlagMod_FlagCover_ptY_frBor
import Theorems.hex_17.hex_bb.Thm_GlobalTheory_FlagTan_fromTest_of_isLocalRing
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime genVal)
open GlobalTheory.Adelic (ptOf le_iff_ptOf_mem ptOf_comp resPt ptOf_resPt valR_ne_zero_iff LinSys)
open GlobalTheory.FlatLine (idem evR_idem idem_mem_suppOn)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y) (Z : Comp Xo c)
namespace GlobalTheory.CompHS
theorem _root_.solution (h : GenFrEx Xo c) {L : Type} [Field L] [Algebra c.F L] (Q : FrPt Xo c L)
    (hQ : LiesOn Z Q) : ptOf (X.ptY (genFr h Z)) ⤳ ptOf (X.ptY Q) := by
  obtain ⟨C, ψ, z, t', hz, hb⟩ := (Reg.evLaws_genFr_atlas E H Dw l Xo c).2.2.2 h L Q
  have hsp : ptOf (X.ptY (genFr h C.Z)) ⤳ ptOf (X.ptY Q) := by
    rw [X.ptY_frBor C.bor, ← X.ptY_frMap C.gen, ← X.ptY_frBor hb, ← X.ptY_frMap hz, ptOf_comp, ptOf_comp]
    refine Specializes.map ?_ (X.ptY C.y).continuous
    refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
    show ((spMap _ (IsLocalRing.closedPoint _) : Sp C.R) : PrimeSpectrum C.R).asIdeal ≤
      ((spMap _ (IsLocalRing.closedPoint _) : Sp C.R) : PrimeSpectrum C.R).asIdeal
    rw [asIdeal_spMap_closedPoint, asIdeal_spMap_closedPoint]
    refine le_of_eq_of_le ((RingHom.injective_iff_ker_eq_bot _).1 ?_) bot_le
    exact Subtype.val_injective
  have hZ : C.Z = Z := by
    have h1 : ptOf (X.ptY Q) ∈ X.π ⁻¹ᵁ barComp Y Z := (le_iff_ptOf_mem _ _).1 ((ptY_le_iff X Z Q).2 hQ)
    have h2 := hsp.mem_open (Opens.isOpen _) h1
    have hl : LiesOn Z (genFr h C.Z) := (ptY_le_iff X Z _).1 ((le_iff_ptOf_mem _ _).2 h2)
    by_contra hne
    have h3 := GlobalTheory.AllWt.evC_eq_zero h hne (idem_mem_suppOn Z)
    rw [evC, evR_idem hl (GlobalTheory.FlagTan.fromTest_of_isLocalRing _)] at h3
    exact one_ne_zero h3
  exact hZ ▸ hsp
end GlobalTheory.CompHS
