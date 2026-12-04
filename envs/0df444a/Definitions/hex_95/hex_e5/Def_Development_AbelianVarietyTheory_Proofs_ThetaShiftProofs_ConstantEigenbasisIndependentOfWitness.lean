-- Prove2me | Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:04:55.690076+00:00
-- url     : https://prove2.me/theorems/95e5fb0f-5c88-5630-8d82-d1241356ddc9
-- title:
--   Constant Eigenbasis Independent Of Witness
-- statement:
--   Definitions and structural lemmas for Constant Eigenbasis Independent Of Witness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5e.hex_e5.Thm_GlobalTheory_ConstLie_Tr_smul
import Theorems.hex_45.hex_fb.Thm_GlobalTheory_ConstLie_exists_tr_down
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d0.hex_a4.Thm_GlobalTheory_TorusModel_isSmulPt_smulPt
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
import Theorems.hex_75.hex_49.Thm_GlobalTheory_TorusModel_smulPt_b
import Theorems.hex_89.hex_10.Thm_GlobalTheory_TorusModel_smulPt_val
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section Transport
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : R₀ →+* R} {φ : D.P.A.left ⟶ D₀.P.A.left} {w : LB.Iso D.P.L (D₀.P.L.pull φ)} {e : D₀.X → D.X}
section
variable {T : Over (Sp R)} {T₀ : Over (Sp R₀)} {h : T.left ⟶ T₀.left}
end
end Transport
section Same
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam Formalism.L2.Pj
variable {A : Type} [CommRing A] [IsDomain A] {D₀ D₁ : DegPre A} (p : IsPullDeg (RingHom.id A) D₀ D₁)
def Cor (ν' : GtPt D₁ (epsR A)) (ν : GtPt D₀ (epsR A)) : Prop := Tr p.w p.xe.symm (𝟙 (epsR A).left) ν' ν
theorem grp : IsGrpPullback D₁.P.A D₀.P.A (spMap (RingHom.id A)) (prj p) :=
  have := p.e_hom
  ((isGrpPullback_of_iso p.e).comp (isGrpPullback_pullback D₀.P.A (specOf (RingHom.id A)))).congr
    (Category.id_comp _) rfl
omit [IsDomain A] in
theorem over_id : 𝟙 (epsR A).left ≫ (epsR A).hom = (epsR A).hom ≫ spMap (RingHom.id A) :=
  (Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg _ (Spec.map_id _).symm))
variable {p}
variable (p) in
theorem exists_cor_left (hG : GlobalFnsSt) (ν : GtPt D₀ (epsR A)) : ∃ ν', Cor p ν' ν :=
  exists_tr_down hG (grp p) p.w_gen p.xe.symm
    (fun y => by have := p.c_pr (p.xe.symm y); rwa [p.xe.apply_symm_apply] at this) _ over_id ν
theorem Cor.smulPt (hG : GlobalFnsSt) {O : Type} [CommRing O] [StarRing O] [Module O D₁.X] [Module O D₀.X]
    (oa₁ : D₁.OAct O) (oa₀ : D₀.OAct O) (hl : ∀ (a : O) x, p.xe (a • x) = a • p.xe x)
    (ho : ∀ a, (oa₁.onB.act a).left ≫ prj p = prj p ≫ (oa₀.onB.act a).left) (a : O)
    {ν' : GtPt D₁ (epsR A)} {ν : GtPt D₀ (epsR A)} (h : Cor p ν' ν) :
    Cor p (smulPt hG oa₁ a ν') (smulPt hG oa₀ a ν) := by
  obtain ⟨ξ', hξ⟩ := exists_cor_left p hG (TorusModel.smulPt hG oa₀ a ν)
  have s := Tr.smul hG (grp p) p.w_gen p.xe.symm.surjective oa₁ oa₀
    (fun a x => p.xe.injective (by rw [hl, p.xe.apply_symm_apply, p.xe.apply_symm_apply])) ho a over_id h hξ
    (isSmulPt_smulPt hG oa₀ a ν)
  obtain ⟨b, v⟩ := (isSmulPt_iff hG oa₁ _ _ _).1 s
  obtain rfl : ξ' = TorusModel.smulPt hG oa₁ a ν' :=
    pt_ext (b.trans (smulPt_b hG oa₁ a ν').symm) fun χ y J hJ => (v χ y J hJ).trans (smulPt_val hG oa₁ a ν' χ hJ).symm
  exact hξ
end Same
section Algebra
open Matrix
variable {A : Type} [CommRing A] {g m : ℕ}
end Algebra
section Lie
open ReciprocityTheory.ChartRestriction.G.Chart hiding spMap spMap_comp
open Matrix
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
variable [IsLocalRing R] [Smooth G.hom] {g : ℕ} {v : Fin g → (epsR R ⟶ G)} (hv : IsLieBasis v)
include hv
end Lie
section ThetaShiftProofs
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.TorusModel Formalism.L2.Pj Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts isLieComb_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] {b : O →+* A} (hG : GlobalFnsSt) {a : ArcIn Dw l β A b}
def IsEig (r : 𝓞 E →+* A) (ν : GtPt a.D₀ (epsR A)) : Prop :=
  letI := H.starRing
  ∀ x : 𝓞 E, GtComb (fun _ : Fin 1 => r x) (fun _ => ν) (smulPt hG a.oa x ν)
def IsEigBasis (r : 𝓞 E →+* A) {m : ℕ} (u : Fin m → GtPt a.D₀ (epsR A)) : Prop :=
  (∀ k, GtTanR (u k) ∧ IsEig hG r (u k)) ∧ ∀ ν, GtTanR ν → IsEig hG r ν → ∃! cf : Fin m → A, GtComb cf u ν
variable [IsLocalRing A] [IsNoetherianRing A] {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
include hG
end ThetaShiftProofs
end GlobalTheory.ArcBasisIndep
namespace GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
end GlobalTheory.ArcBasisIndep


