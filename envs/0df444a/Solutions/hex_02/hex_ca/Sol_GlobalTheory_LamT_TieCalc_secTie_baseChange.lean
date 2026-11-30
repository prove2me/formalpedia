-- Prove2me | solution 1 for GlobalTheory.LamT.TieCalc.secTie_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:20.211543+00:00
-- url     : https://prove2.me/submissions/e4458117-109d-4be8-a458-73eeb2bf988f

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_eb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LiftBaseChange
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_a4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionCalculus
import Definitions.hex_03.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SecTieBaseChange
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_LamT_TieCalc_isoMaps_iff
import Theorems.hex_8e.hex_75.Thm_GlobalTheory_LamT_TieCalc_exists_canon
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_LamT_TieCalc_canon_mem
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_LamT_TieCalc_secTie_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_Frames_SecCalc_pm_ext
import Theorems.hex_10.hex_3d.Thm_GlobalTheory_LiftBaseChange_rigIso_comp
import Theorems.hex_11.hex_43.Thm_P2M_GlobalTheory_Frames_SecCalc_scal_one__7e65ea0a63c7
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT GlobalTheory.LamT.TieCalc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {t : SAB H (Sp S)} (m : SABMap t Xo.univ.t x)
namespace GlobalTheory.LamT.TieCalc
theorem _root_.solution {th : LB.Sec t.PP.L} {s : LB.Sec (PPx x)} (h : SecTie m th s) {S' : Type} [CommRing S']
    (φ : S →+* S') {x' : Sp S' ⟶ Xo.X} {t'' : SAB H (Sp S')} (m' : SABMap t'' Xo.univ.t x')
    (n : SABMap t'' t (spMap φ)) (s' : LB.Sec (PPx x')) (w : LB.Iso t''.PP.L (t.PP.L.pull n.φ))
    (θ : LB.Sec (t.PP.L.pull n.φ)) (th' : LB.Sec t''.PP.L) (hx : x' = spMap φ ≫ x) (hφ : m'.φ = n.φ ≫ m.φ)
    (hb : SecBC φ 1 x x' s s') (hw : RigIso n w) (hθ : PullSec n.φ th θ) :
    SecTie m' th' s' ↔ IsoMaps w th' θ := by
  obtain ⟨g, hs, hf⟩ := exists_canon m
  obtain ⟨g', hs', hf'⟩ := exists_canon m'
  obtain ⟨w₁, -, hw₁, -⟩ := id h
  obtain ⟨w₂, hw₂, T⟩ := GlobalTheory.LiftBaseChange.rigIso_comp m n m' hx hφ hw₁ hw
  obtain ⟨pm, ps, pf, hp⟩ := hb
  have eg : g' ≫ pm = n.φ ≫ g := by
    apply SecCalc.pm_ext
    · rw [Category.assoc, ps, hs', Category.assoc, hs, hφ]
    · rw [Category.assoc, pf, ← Category.assoc, hf', Category.assoc, hf]
      exact n.cart.1.w.symm
  have ept : ∀ y, m'.φ y = m.φ (n.φ y) := fun y => by rw [hφ]; rfl
  rw [secTie_iff m hw₁ hs hf] at h
  rw [secTie_iff m' hw₂ hs' hf', isoMaps_iff]
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ t''.G.left) (z : Z) (j : Xo.univ.t.PP.L.ι) (i : t.PP.L.ι),
      m.φ (n.φ (r z)) ∈ Xo.univ.t.PP.L.U j → n.φ (r z) ∈ t.PP.L.U i →
      gs (r ≫ g') z ((PPx x').U (fun _ => j)) (s'.f (fun _ => j)) =
        (gw w₁ (r ≫ n.φ) z j i).val * gs r z _ (θ.f (fun _ => i)) := by
    intro Z r z j i hj hi
    have a₁ : (r ≫ g') z ∈ (PPx x').U (fun _ => j) := canon_mem m' hs' j _ (by rw [ept]; exact hj)
    have le : (t.PP.L.pull n.φ).U (fun _ => i) ≤ n.φ ⁻¹ᵁ t.PP.L.U i := fun q hq => mem_pull.1 hq
    have e₁ := hp (fun _ => j) (SecCalc.ppx_le pm ps _)
    rw [SecCalc.scal_one' x (fun _ => j), _root_.one_mul] at e₁
    rw [hθ (fun _ => i) le, gs_appLE n.φ _ _ le r z (mem_pull.2 hi), ← h Z (r ≫ n.φ) z j i hj hi, ← e₁,
      gs_appLE pm _ _ _ (r ≫ g') z a₁, Category.assoc, Category.assoc, eg]
  constructor
  · intro h' Z r z i k hi hk
    obtain ⟨j, hj⟩ := exists_chart Xo.univ.t.PP.isLB (m.φ (n.φ (r z)))
    have e := (key Z r z j i hj hi).symm.trans (h' Z r z j k (by rw [ept]; exact hj) hk)
    rw [T Z r z j i k hj hi hk, Units.val_mul, _root_.mul_assoc] at e
    exact (Units.mul_right_inj _).1 e
  · intro h' Z r z j k hj hk
    obtain ⟨i, hi⟩ := exists_chart t.PP.isLB (n.φ (r z))
    rw [ept] at hj
    rw [key Z r z j i hj hi, h' Z r z i k hi hk, T Z r z j i k hj hi hk, Units.val_mul, _root_.mul_assoc]
end GlobalTheory.LamT.TieCalc
