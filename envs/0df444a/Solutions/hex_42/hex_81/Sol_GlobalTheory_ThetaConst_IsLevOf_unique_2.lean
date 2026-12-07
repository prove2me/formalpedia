-- Prove2me | solution 2 for GlobalTheory.ThetaConst.IsLevOf.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:58:08.811606+00:00
-- url     : https://prove2.me/submissions/79e6390f-6b1d-48ef-90da-da4b7d64c4d9

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_5b.hex_55.Thm_GlobalTheory_ThetaConst_isPrimitiveRoot_rootOn
import Theorems.hex_da.hex_66.Thm_GlobalTheory_ThetaConst_IsLevWith_baseChange
import Theorems.hex_e2.hex_95.Thm_GlobalTheory_ThetaConst_IsLevWith_unique_field
import Theorems.hex_88.hex_81.Thm_GlobalTheory_FullLevel_baseChange
import Theorems.hex_a0.hex_43.Thm_GlobalTheory_FullLevel_pow_eq_one
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f3.hex_83.Thm_GlobalTheory_UnivPairing_isNilpotent_of_geometric
import Theorems.hex_33.hex_2f.Thm_GlobalTheory_exists_isIdempotentElem_torsion_eq
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
namespace GlobalTheory.ThetaConst
namespace IsLevOf
theorem _root_.solution {k : ℕ} {S : Type} [CommRing S] [Algebra c.F S] {x0 : Sp S ⟶ Xo.X}
    {ev ev' : LatMod Dw k → (ptO Xo x0 ⟶ Xo.univ.t.G)} (h : IsLevOf Xo c k x0 ev) (h' : IsLevOf Xo c k x0 ev') :
    ev = ev' := by
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos h.1 (by have := l.three_le; omega)
  funext q
  obtain ⟨e, he, He⟩ := exists_isIdempotentElem_torsion_eq GlobalTheory.firstFiveLaws.1 E H Dw l Xo S x0 k hk0 (ev q) (ev' q)
    (FullLevel.pow_eq_one Xo h.2.1 q) (FullLevel.pow_eq_one Xo h'.2.1 q)
  obtain ⟨n, hn⟩ : IsNilpotent (1 - e) := UnivPairing.isNilpotent_of_geometric fun K _ _ χ => by
    let g : ptO Xo (spMap χ ≫ x0) ⟶ ptO Xo x0 := Over.homMk (spMap χ) rfl
    have := (h.2.baseChange χ g rfl).unique_field h.1 (isPrimitiveRoot_rootOn c h.1 K χ) (h'.2.baseChange χ g rfl)
    rw [map_sub, map_one, (He K χ).2 (congrArg CommaMorphism.left (congrFun this q)), sub_self]
  have h1 : e = 1 := by
    have := he.one_sub.pow_succ_eq n
    rw [pow_succ, hn, MulZeroClass.zero_mul] at this
    exact (sub_eq_zero.1 this.symm).symm
  have h2 := (He S (RingHom.id S)).1 h1
  have h3 : spMap (RingHom.id S) = 𝟙 _ := Spec.map_id (CommRingCat.of S)
  rw [h3] at h2
  exact Over.OverMorphism.ext ((Category.id_comp _).symm.trans (h2.trans (Category.id_comp _)))
end IsLevOf
end GlobalTheory.ThetaConst
