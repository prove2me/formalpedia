-- Prove2me | solution 1 for GlobalTheory.T.arcData_descends_principalIdealSubring
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:23:02.373646+00:00
-- url     : https://prove2.me/submissions/b7a648eb-0f0f-414d-aadd-b8e9126db0bc

import Mathlib
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubring
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubringStatement
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_a3.hex_77.Thm_GlobalTheory_ArcCM_psiUnitOn_of_tauCan
import Theorems.hex_76.hex_36.Thm_GlobalTheory_ArcDescent_exists_common_closed
import Theorems.hex_bf.hex_52.Thm_GlobalTheory_ArcDescent_exists_oAct_down
import Theorems.hex_05.hex_63.Thm_GlobalTheory_ArcDescent_exists_subTate
import Theorems.hex_af.hex_10.Thm_GlobalTheory_ArcDescent_psiRelation_descends_field_to_subring
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_ArcPull_eq_pullQk_iff
import Theorems.hex_6c.hex_ef.Thm_GlobalTheory_ArcPull_equiv_pullQk
import Theorems.hex_75.hex_da.Thm_GlobalTheory_ArcPull_fracMap_algebraMap
import Theorems.hex_1c.hex_93.Thm_GlobalTheory_ArcPull_isPullGtF_ext
import Theorems.hex_2c.hex_db.Thm_GlobalTheory_DetExtend_lieMult_extend
import Theorems.hex_1b.hex_eb.Thm_GlobalTheory_FieldPull_det_iff
import Theorems.hex_37.hex_bf.Thm_GlobalTheory_FieldPull_exists_pushTate
import Theorems.hex_d0.hex_3a.Thm_GlobalTheory_LiftExt_qkExt_trans
import Theorems.hex_f7.hex_9a.Thm_GlobalTheory_TauCanPull_tauCan_iff
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_75.hex_00.Thm_GlobalTheory_TorusExt_exists_good_chart
import Theorems.hex_ba.hex_60.Thm_GlobalTheory_TorusExt_extMap_left
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_TorusExt_gtExt_b
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_TorusExt_gtExt_iota
import Theorems.hex_01.hex_54.Thm_GlobalTheory_TorusExt_gtExt_val
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_TorusExt_gt_ext_val_at
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_TorusExt_isIota_iota
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_TorusExt_qkExt_congr
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_47.hex_d5.Thm_GlobalTheory_psiEven_tauBimult_of_isPullDeg_injective
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end Val
end GlobalTheory.ArcExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end Val
end GlobalTheory.ArcExt
end
end
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
variable (L : LB X)
variable {L} {K K' : Type} [Fintype K] [Fintype K']
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end Val
end GlobalTheory.ArcExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end Val
end GlobalTheory.ArcExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
variable {J : (Sp F ⟶ X) → L.ι} (hJ : ∀ ψ : Sp F ⟶ X, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) {J' : (Sp F' ⟶ X) → L.ι}
  (hJ' : ∀ ψ, J' (spMap f ≫ ψ) = J ψ) {φ : K → (Y ⟶ X)} {ε : K → ℤ}
include hJ hJ'
end Val
end GlobalTheory.ArcExt
end
end
section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
section Values
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
variable {F : Type} [Field F]
end Values
end GlobalTheory.TorusExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
section Val
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end Val
end GlobalTheory.ArcExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
end GlobalTheory.ArcExt
end
end
section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
end GlobalTheory.TorusExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
end GlobalTheory.ArcExt
end
end
section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
end GlobalTheory.TorusExt
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ArcExt
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
variable (hB : D.TauBimult) {k : ℕ}
end GlobalTheory.ArcExt
end
end
section
noncomputable section
namespace GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open NumberField GlobalTheory.TorusExt
section Qk
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'}
end Qk
end GlobalTheory.ArcPull
end
end
section
noncomputable section
namespace GlobalTheory.ArcDescent
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.PsiRelationDescent
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {R K : Type} [CommRing R] [IsDomain R] [CharZero R] [Field K] {f : R →+* K}
  {b : O →+* R}
open Classical
theorem geom_down (hL : Laws) (hφ : Function.Injective f) (a' : ArcIn Dw l β K (f.comp b)) {D₀ : DegPre R}
    (p : IsPullDeg f D₀ a'.D₀) [Module (𝓞 E) D₀.X] (oa : letI := H.starRing; D₀.OAct (𝓞 E)) (hB : D₀.TauBimult)
    (hx : ∀ (a : 𝓞 E) y, p.xe (a • y) = a • p.xe y)
    (ho : letI := H.starRing; ∀ a, (a'.oa.onB.act a).left ≫ proj p = proj p ≫ (oa.onB.act a).left)
    (eta : Dw.La → QkPt D₀ (FractionRing R) l.M) (etaA : Dw.La → QkPt D₀ (FractionRing R) l.A)
    (h₁ : ∀ v, IsPullQk p (eta v) (a'.eta v)) (h₂ : ∀ v, IsPullQk p (etaA v) (a'.etaA v))
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (r z : O)
    (hr : ((β r : c.F) : ℂ) = H.rt0) (hz : ((β z : c.F) : ℂ) = zeta l.A) (f₀ : R →+* F)
    (hf₀ : f₀ = (algebraMap (FractionRing R) F).comp (algebraMap R _)) : letI := H.starRing
    (∀ τ : 𝓞 E →+* F, ∃ n, LieMult (ofRingAct oa.onB.toRingAct) (spMap f₀) τ n ∧
      n + Module.finrank (𝓞 E) D₀.X = if τ H.rt = f₀ (b r) then Dw.p else Dw.q) ∧
    ∃ I : TateIsoQ Dw D₀ oa F, (I.ζ l.A : F) = f₀ (b z) ∧
      (∀ a q, QkExt (algebraMap _ F) (etaA a) q → QkPt.Equiv D₀ F q (I.ev l.A a)) ∧
      ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), ∀ q,
        QkExt (algebraMap _ F) (eta a) q → QkPt.Equiv D₀ F q (I.ev l.M a) := by
  let _ := H.starRing
  have hG := hL.globalFns
  subst hf₀
  obtain ⟨F', _, _, g, j, hgj⟩ := exists_common_closed (algebraMap (FractionRing R) F) (fracMap hφ)
  let _ : Algebra (FractionRing K) F' := j.toAlgebra
  let _ : Algebra (FractionRing R) F' := (g.comp (algebraMap (FractionRing R) F)).toAlgebra
  have hg : g.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F' := rfl
  have hF : ArcPull.Compat f F' := fun x =>
    (RingHom.congr_fun hgj (algebraMap R _ x)).trans (congrArg j (fracMap_algebraMap hφ x))
  have : CharZero F := charZero_of_injective_ringHom
    (f := (algebraMap (FractionRing R) F).comp (algebraMap R _))
    ((algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _))
  obtain ⟨k₁, I', k₂, k₃, k₄⟩ := a'.geom F' r z hr hz _ rfl
  obtain ⟨I₁, e₁, e₂⟩ := FieldPull.exists_pushTate hG p hx ho hB a'.bimult hF I'
  obtain ⟨I, e₃, e₄⟩ := exists_subTate g hg hB hL I₁
  have lev : ∀ {k : ℕ} (_ : 0 < k) (x : QkPt D₀ (FractionRing R) k) (x' : QkPt a'.D₀ (FractionRing K) k) (v : Dw.La),
      IsPullQk p x x' → (∀ q, QkExt (algebraMap _ F') x' q → QkPt.Equiv a'.D₀ F' q (I'.ev k v)) →
      ∀ q, QkExt (algebraMap _ F) x q → QkPt.Equiv D₀ F q (I.ev k v) := by
    intro k hk x x' v hp he q hq
    have u := LiftExt.qkExt_trans hq ((qkExt_iff hB g hg q _).2 rfl)
    obtain ⟨q', hq', -⟩ := existsUnique_qkExt (F' := F') a'.bimult (algebraMap (FractionRing K) F')
      (RingHom.comp_id _) x'
    have w := he q' hq'
    rw [(eq_pullQk_iff p hG hF hB a'.bimult _ q').2 (hp.ext hF u hq'), e₂, equiv_pullQk, ← e₄ k v hk] at w
    exact (ArcExt.equiv_qkExt_iff g hg hB _ _).1 w
  refine ⟨fun τ => ?_, I, g.injective ?_, fun v => lev l.A_pos _ _ v (h₂ v) (k₃ v),
    fun v hv => lev (by have := l.three_le; omega) _ _ v (h₁ v) (k₄ v hv)⟩
  · obtain ⟨n, m₁, m₂⟩ := (FieldPull.det_iff p hx ho hF _ _).1 (k₁ (g.comp τ))
    have := D₀.P.isAb.smooth
    refine ⟨n, (DetExtend.lieMult_extend g _ _ τ n).1 ?_, m₂.trans ?_⟩
    · rw [← spMap_comp, ← RingHom.comp_assoc, hg]; exact m₁
    · have e : ((algebraMap (FractionRing K) F').comp (algebraMap K _)) (f.comp b r) =
          g (((algebraMap (FractionRing R) F).comp (algebraMap R _)) (b r)) := (hF (b r)).symm
      rw [e, RingHom.comp_apply, g.injective.eq_iff]
  · rw [e₃ _ l.A_pos, e₁, k₂]
    exact (hF (b z)).symm
end Main
end
end GlobalTheory.ArcDescent
end
end
section
noncomputable section
namespace GlobalTheory.ArcDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
theorem exists_arcIn_down : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (R R' : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] [Field R'] (f : R →+* R') (b : O →+* R) (b' : O →+* R') (a' : ArcIn Dw l β R' b') (D₀ : Out.DegPre R) (p : Out.IsPullDeg f D₀ a'.D₀) (n : ℕ), letI := H.starRing; ∀ oB : D₀.P.OAct (𝓞 E), Function.Injective f → b' = f.comp b → 0 < n → TauCan a'.D₀ n → (∀ x, (a'.oa.onB.act x).left ≫ prj p = prj p ≫ (oB.act x).left) → (∀ v, ∃ q, GlobalTheory.ArcPull.IsPullQk p q (a'.eta v)) → (∀ v, ∃ q, GlobalTheory.ArcPull.IsPullQk p q (a'.etaA v)) → ∃ (a : ArcIn Dw l β R b) (p' : Out.IsPullDeg f a.D₀ a'.D₀), a.D₀ = D₀ ∧ HEq p' p ∧ InBC f a a' p' ∧ TauCan a.D₀ n := by
  intro hK E _ _ _ H Dw l c O _ β R R' _ _ _ _ _ _ f b b' a' D₀ p n oB hφ hb hn hτ ho h₁ h₂
  subst hb
  let _ := H.starRing
  have hG := hK.laws.globalFns
  let _ : Module (𝓞 E) D₀.X := p.xe.symm.module (𝓞 E)
  have hx : ∀ (a : 𝓞 E) y, p.xe (a • y) = a • p.xe y := fun a y => by
    show _ = p.xe (a • p.xe.symm (p.xe y))
    rw [AddEquiv.symm_apply_apply]
  have hx' : ∀ (a : 𝓞 E) y, p.xe.symm (a • y) = a • p.xe.symm y := fun a y => p.xe.symm_apply_apply _
  obtain ⟨oa, rfl⟩ := exists_oAct_down p hG hφ oB a'.oa hx ho
  obtain ⟨he, hB⟩ := psiEven_tauBimult_of_isPullDeg_injective hG R R' f hφ D₀ a'.D₀ p
  have he := he a'.even
  have hB := hB a'.bimult
  have hτ₀ := (TauCanPull.tauCan_iff p hφ n).2 hτ
  choose eta h₁ using h₁
  choose etaA h₂ using h₂
  refine ⟨{
      D₀ := D₀
      oa := oa
      nontriv := have := a'.nontriv; p.xe.symm.toEquiv.nontrivial
      even := he
      bimult := hB
      gen := psiUnitOn_of_tauCan hK R D₀ n hn he hB hτ₀
      w0 := psiRelation_descends_field_to_subring p hG hφ oa a'.oa hx ho _ a'.w0
      be := a'.be.comp p.xe.symm.toAddMonoidHom.toIntLinearMap p.xe.symm.toAddMonoidHom.toIntLinearMap
      be_symm := fun y z => a'.be_symm (p.xe.symm y) (p.xe.symm z)
      be_pos := fun y hy => a'.be_pos (p.xe.symm y) (p.xe.symm.map_ne_zero_iff.2 hy)
      be_adj := fun x y z => by
        show a'.be (p.xe.symm (x • y)) (p.xe.symm z) = a'.be (p.xe.symm y) (p.xe.symm (H.bar x • z))
        rw [hx', hx', a'.be_adj]
      be_dvd := fun y z => a'.be_dvd (p.xe.symm y) (p.xe.symm z)
      eta := eta
      etaA := etaA
      geom := fun F _ _ _ r z hr hz f₀ hf₀ => geom_down hK.laws hφ a' p oa hB hx ho eta etaA h₁ h₂ F r z hr hz f₀ hf₀ },
    p, rfl, HEq.rfl, ⟨rfl, hx, fun y z => ?_, ho, h₁, h₂⟩, hτ₀⟩
  show _ = a'.be (p.xe.symm (p.xe y)) (p.xe.symm (p.xe z))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
end GlobalTheory.ArcDescent
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
set_option maxHeartbeats 1000000
theorem solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (R R' : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] [Field R'] (f : R →+* R') (b : O →+* R) (b' : O →+* R') (a' : ArcIn Dw l β R' b') (D₀ : Out.DegPre R) (p : Out.IsPullDeg f D₀ a'.D₀) (n : ℕ), letI := H.starRing; ∀ oB : D₀.P.OAct (𝓞 E), Function.Injective f → b' = f.comp b → 0 < n → TauCan a'.D₀ n → (∀ x, (a'.oa.onB.act x).left ≫ prj p = prj p ≫ (oB.act x).left) → (∀ v, ∃ q, GlobalTheory.ArcPull.IsPullQk p q (a'.eta v)) → (∀ v, ∃ q, GlobalTheory.ArcPull.IsPullQk p q (a'.etaA v)) → ∃ (a : ArcIn Dw l β R b) (p' : Out.IsPullDeg f a.D₀ a'.D₀), a.D₀ = D₀ ∧ HEq p' p ∧ InBC f a a' p' ∧ TauCan a.D₀ n := by
  first | exact @GlobalTheory.ArcDescent.exists_arcIn_down | exact GlobalTheory.ArcDescent.exists_arcIn_down | (intros; apply GlobalTheory.ArcDescent.exists_arcIn_down <;> assumption)
