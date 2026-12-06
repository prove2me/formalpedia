-- Prove2me | solution 1 for GlobalTheory.T.closedFibre_split_of_arcData_finite_extension
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:09:04.220107+00:00
-- url     : https://prove2.me/submissions/20acc95a-26f6-4b71-89ec-c0a0324b1404

import Mathlib
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_50.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtensionStatement
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Theorems.hex_3a.hex_08.Thm_GlobalTheory_ArcTransport_base_comm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_ArcTransport_pushF_mul
import Theorems.hex_87.hex_35.Thm_GlobalTheory_ConjIdeal_fix_torsion_of_fix_conj_rel
import Theorems.hex_43.hex_75.Thm_GlobalTheory_MatchRigid_IsTransport_b_comp
import Theorems.hex_89.hex_b3.Thm_GlobalTheory_MatchRigid_aut_eq_id
import Theorems.hex_21.hex_81.Thm_GlobalTheory_MatchRigid_exists_equiv
import Theorems.hex_8a.hex_e9.Thm_GlobalTheory_MatchRigid_exists_rt_zeta
import Theorems.hex_3a.hex_82.Thm_GlobalTheory_MatchRigid_g_eq_of_equiv
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_MatchRigid_lattice_eq
import Theorems.hex_43.hex_91.Thm_GlobalTheory_SplitAtTrait_pull_rel
import Theorems.hex_c2.hex_6c.Thm_GlobalTheory_SplitAtTrait_torus_ext
import Theorems.hex_60.hex_26.Thm_GlobalTheory_SplitTorus_charUnit_val
import Theorems.hex_7a.hex_b4.Thm_GlobalTheory_T_arcDatumMatch_length_symm_preimages
import Theorems.hex_0b.hex_a3.Thm_GlobalTheory_T_exists_completeDVR_residue_galois_automorphisms
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_T_exists_splitTorusExtension_descent_galois_invariant
import Theorems.hex_cd.hex_cb.Thm_GlobalTheory_ThetaRep_eq_one_of_weilIs
import Theorems.hex_d9.hex_0a.Thm_GlobalTheory_TorsionMapInj_qkToAk_injective
import Theorems.hex_0a.hex_24.Thm_GlobalTheory_TorusExt_exists_qkPt_of_torsion
import Theorems.hex_c2.hex_ec.Thm_GlobalTheory_exists_iso_pull_cancel
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_9e.hex_ce.Thm_GlobalTheory_weilIs_iso_iff
import Theorems.hex_6c.hex_9c.Thm_GlobalTheory_weilIs_rosati_iff
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_b9.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_uwIso
import Theorems.hex_4c.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_uwMove
import Theorems.hex_07.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_witMove
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_69.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_hasArcData_iff
import Theorems.hex_f0.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_iso_pair_of_eq
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_4f.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullUnif_of_uniq
import Theorems.hex_75.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_polOActPull
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_84.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkPullExists
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.MatchRigid
theorem fix_torsion (hL : Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) {F : Type} [Field F]
    [IsAlgClosed F] (t : Sp F ⟶ S) {M : ℕ} (hF : (M : F) ≠ 0) {O : Type} [CommRing O] [StarRing O] (o : P.OAct O)
    (bar : O ≃+* O) (hbar : ∀ a, star a = bar a) (I : Ideal O) (hsup : I ⊔ I.map bar = ⊤)
    (hIJ : I * I.map bar ≤ Ideal.span {(M : O)}) (θ : P.A ≅ P.A)
    [IsMonHom θ.hom] (w : LB.Iso P.L (P.L.pull θ.hom.left)) (hw : w.IsGen)
    (hact : ∀ a, o.act a ≫ θ.hom = θ.hom ≫ o.act a)
    (hfix : ∀ a ∈ I.map bar, ∀ x : Over.mk t ⟶ P.A, x ^ M = 1 → (x ≫ o.act a) ≫ θ.hom = x ≫ o.act a)
    (x : Over.mk t ⟶ P.A) (hx : x ^ M = 1) : x ≫ θ.hom = x := by
  have := o.hom
  have hW := hL.weil S P M (Over.mk t)
  refine ConjIdeal.fix_torsion_of_fix_conj_rel bar I hsup M hIJ (A := Γ((Over.mk t).left, ⊤)ˣ)
    (fun a => IsMonHom.monoidHom (o.act a) (Over.mk t)) (fun x => ?_) (fun a b x => ?_) (fun a b x => ?_)
    (fun x y c => WeilIs P.A P.L M x y c) hW.1 (fun x x' y c c' _ _ _ => hW.2.1 x x' y c c')
    (fun x hx h => ThetaRep.eq_one_of_weilIs hL P t hF x hx h) (fun a x y c hx hy h => ?_)
    (IsMonHom.monoidHom θ.hom (Over.mk t)) (fun a x _ => ?_) (fun x y c hx hy h => ?_) hfix x hx
  · show x ≫ o.act 1 = x
    rw [o.map_one, Category.comp_id]
  · show x ≫ o.act (a + b) = (x ≫ o.act a) * (x ≫ o.act b)
    rw [o.map_add, ← MonObj.comp_mul]
    rfl
  · show x ≫ o.act (a * b) = (x ≫ o.act b) ≫ o.act a
    rw [o.map_mul, Category.assoc]
  · refine (weilIs_rosati_iff hL.globalFns hL.cube P _ _ (o.rosati a) M x y hx hy c).2 ?_
    rw [hbar]
    exact h
  · show (x ≫ o.act a) ≫ θ.hom = (x ≫ θ.hom) ≫ o.act a
    rw [Category.assoc, hact, Category.assoc]
  · exact (weilIs_iso_iff hL.globalFns hL.cube P P θ w hw M x y hx hy c).2 h
end GlobalTheory.MatchRigid
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.MatchRigid
section Rigid
open ArcTransport hiding IsTransport exists_transport
open TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
  {a : ArcIn D l β O' b} {R : Type} [CommRing R] [IsDomain R] {f : O' →+* R} {u : R}
  {P : DegPre R} [Module (𝓞 E) P.X] {oP : letI := H.starRing; P.OAct (𝓞 E)}
  {φ₁ φ₂ : P.P.A.left ⟶ a.D₀.P.A.left} {he₁ : eSec P.P.A ≫ φ₁ = spMap f ≫ eSec a.D₀.P.A}
  {he₂ : eSec P.P.A ≫ φ₂ = spMap f ≫ eSec a.D₀.P.A}
  {w₁ : LB.Iso P.P.L (a.D₀.P.L.pull φ₁)} {w₂ : LB.Iso P.P.L (a.D₀.P.L.pull φ₂)} {e₁ e₂ : a.D₀.X ≃ₗ[𝓞 E] P.X}
  {F : Type} [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing O') F] {uF : F}
  (hP : P.TauBimult) (W₁ : Match a f u P oP φ₁ he₁ w₁ e₁) (W₂ : Match a f u P oP φ₂ he₂ w₂ e₂)
  (hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x)))
  (hu : uF = algebraMap (FractionRing R) F (algebraMap R _ u))
  (hrz : ∃ r z : O, ((β r : c.F) : ℂ) = H.rt0 ∧ ((β z : c.F) : ℂ) = zeta l.A)
  (hlev : ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∀ (q₀ : QkPt a.D₀ F l.M)
    (q₁ q₂ : QkPt P F l.M), QkExt (algebraMap _ F) (a.eta v) q₀ → IsTransport a w₁ e₁ uF q₀ q₁ →
      IsTransport a w₂ e₂ uF q₀ q₂ → QkPt.Equiv P F q₁ q₂)
include hP W₁ W₂ hF hu hrz hlev
theorem map_eq [IsNoetherianRing R] (hL : Laws) (hM : (l.M : F) ≠ 0) : φ₁ = φ₂ := by
  letI := H.starRing
  have h₀ : l.M ≠ 0 := (lt_of_lt_of_le three_pos l.three_le).ne'
  obtain ⟨p₁, g₁, -, a₁, -, -⟩ := id W₁
  obtain ⟨p₂, g₂, -, a₂, -, -⟩ := id W₂
  obtain ⟨θ, hθ, hφ⟩ := grpPullback_iso p₁ p₂
  obtain ⟨wθ, -, hg, -, -⟩ := exists_iso_pull_cancel a.D₀.P.isLB P.P.isLB P.P.isLB hφ w₁ w₂ g₁ g₂
  have hact : ∀ x, oP.onB.act x ≫ θ.hom = θ.hom ≫ oP.onB.act x := fun x => by
    apply Over.OverMorphism.ext
    apply p₂.1.hom_ext
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hφ, a₁, a₂, ← Category.assoc, hφ]
    · rw [Over.w, Over.w]
  let j : R →+* F := (algebraMap (FractionRing R) F).comp (algebraMap R _)
  have hj : Function.Injective j := (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)
  have : IsDominant (spMap j) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j).2 (by
      rw [(RingHom.injective_iff_ker_eq_bot j).1 hj]; exact bot_le)⟩
  have : IsDominant (jFK (R := R) F ≫ jK R) := by
    rw [show jFK (R := R) F ≫ jK R = spMap j from (spMap_comp _ _).symm]
    exact this
  have hT := base_comm hF
  have key : θ.hom = 𝟙 _ := by
    refine aut_eq_id hL P.P (jFK (R := R) F ≫ jK R) l.three_le hM θ wθ hg
      (fix_torsion hL P.P _ hM oP.onB H.bar (fun _ => rfl) l.Mb l.coprime l.prod.le θ wθ hg hact fun x hx y hy => ?_)
    let Φ : (TF (R := R) F ⟶ P.P.A) →* (TF (R := O') F ⟶ a.D₀.P.A) := MonoidHom.mk' (pushF p₁ hT) (pushF_mul p₁ hT)
    obtain ⟨p, hp, hb⟩ := exists_qkPt_of_torsion a.bimult h₀ (b := Φ y) (by rw [← map_pow, hy, map_one])
    obtain ⟨q₁, q₂, t₁, t₂, hq⟩ := exists_equiv hP W₁ W₂ hF hu hrz hlev hL.globalFns hx p
    have hy : (qkSmul a.bimult hL.globalFns a.oa x p).y = 0 := (congrArg (x • ·) hp).trans (smul_zero x)
    have hg := g_eq_of_equiv hP h₀ hq (by rw [t₁.1, hy, map_zero]) (by rw [t₂.1, hy, map_zero])
    have b₀ : (qkSmul a.bimult hL.globalFns a.oa x p).g.b.left = (y ≫ oP.onB.act x).left ≫ φ₁ := by
      refine (congrArg Over.Hom.left (gtSmul_b hL.globalFns a.oa x p.g)).trans ?_
      rw [hb, Over.comp_left, Over.comp_left, Category.assoc, a₁, ← Category.assoc]
      rfl
    have b₁ : q₁.g.b.left = (y ≫ oP.onB.act x).left :=
      p₁.1.hom_ext (t₁.b_comp.trans b₀) (by rw [Over.w, Over.w])
    refine Over.OverMorphism.ext (p₂.1.hom_ext ?_ (by rw [Over.w, Over.w]))
    rw [Over.comp_left, Category.assoc, hφ, ← b₀, ← t₂.b_comp, hg, b₁]
  rw [← hφ, key, Over.id_left, Category.id_comp]
end Rigid
end GlobalTheory.MatchRigid
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.MatchRigid
theorem rigid : Laws → Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (W₀ : ValuationSubring ℂ) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (f : O' →+* R) (u : R), Function.Injective f → ∀ (P : DegPre R) [Module (𝓞 E) P.X] (oP : letI := H.starRing; P.OAct (𝓞 E)) (φ₁ φ₂ : P.P.A.left ⟶ a.D₀.P.A.left) (he₁ : eSec P.P.A ≫ φ₁ = spMap f ≫ eSec a.D₀.P.A) (he₂ : eSec P.P.A ≫ φ₂ = spMap f ≫ eSec a.D₀.P.A) (w₁ : LB.Iso P.P.L (a.D₀.P.L.pull φ₁)) (w₂ : LB.Iso P.P.L (a.D₀.P.L.pull φ₂)) (e₁ e₂ : a.D₀.X ≃ₗ[𝓞 E] P.X), P.TauBimult → Match a f u P oP φ₁ he₁ w₁ e₁ → Match a f u P oP φ₂ he₂ w₂ e₂ → (∀ y, a.be (e₁.symm y) (e₁.symm y) = a.be (e₂.symm y) (e₂.symm y)) → (∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing O') F] (uF : F), (∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x))) → uF = algebraMap (FractionRing R) F (algebraMap R _ u) → ∀ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), ∀ (q₀ : QkPt a.D₀ F l.M) (q₁ q₂ : QkPt P F l.M), QkExt (algebraMap _ F) (a.eta v) q₀ → q₁.y = e₁ q₀.y → q₂.y = e₂ q₀.y → (∀ z, GenRel w₁ (q₁.g.s (e₁ z)) (q₀.g.s z) (uF ^ (a.be q₀.y z / l.M))) → (∀ z, GenRel w₂ (q₂.g.s (e₂ z)) (q₀.g.s z) (uF ^ (a.be q₀.y z / l.M))) → QkPt.Equiv P F q₁ q₂) → φ₁ = φ₂ ∧ e₁ = e₂ ∧ HEq w₁ w₂ := by
  intro hL _ E _ _ _ H D l c W₀ O' _ _ _ b a R _ _ _ f u hf P _ oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ hP W₁ W₂ hbe hlev
  let F := AlgebraicClosure (FractionRing R)
  let g : O' →+* F := ((algebraMap (FractionRing R) F).comp (algebraMap R (FractionRing R))).comp f
  have hg : Function.Injective g :=
    ((algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)).comp hf
  letI : Algebra (FractionRing O') F := (IsFractionRing.lift (K := FractionRing O') hg).toAlgebra
  have hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) =
      algebraMap (FractionRing R) F (algebraMap R _ (f x)) :=
    fun x => IsFractionRing.lift_algebraMap (K := FractionRing O') hg x
  have hM : (l.M : F) ≠ 0 := by
    rw [← map_natCast g, map_ne_zero_iff g hg]
    exact Nat.cast_ne_zero.2 (lt_of_lt_of_le three_pos l.three_le).ne'
  have hl := fun v hv q₀ q₁ q₂ hq (t₁ : IsTransport a w₁ e₁ _ q₀ q₁) (t₂ : IsTransport a w₂ e₂ _ q₀ q₂) =>
    hlev F _ hF rfl v hv q₀ q₁ q₂ hq t₁.1 t₂.1 t₁.2 t₂.2
  have hφ := map_eq hP W₁ W₂ hF rfl (exists_rt_zeta c W₀) hl hL hM
  refine ⟨hφ, lattice_eq hP W₁ W₂ hF rfl (exists_rt_zeta c W₀) hl hL hM hbe, ?_⟩
  subst hφ
  exact heq_of_eq (rigidified_iso_unique hL.globalFns P.P a.D₀.P.isLB φ₁ w₁ w₂ W₁.2.1 W₂.2.1 _ _ W₁.2.2.1 W₂.2.2.1)
end GlobalTheory.MatchRigid
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
set_option maxHeartbeats 3200000
theorem same_rel (hL : Laws) (h2 : Laws2) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hadm : AdmBase R I) {f : O' →+* R} {u : R}
    (hf : ∀ x, x ≠ 0 → IsUnit (f x)) (hu' : ¬ IsUnit u) {χ : Sp R ⟶ Y.X} (W W' : ArcWit Y a I f u χ)
    (y : Sp (FractionRing R) ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R ≫ χ) (e : ℕ) {T : Scheme.{0}}
    (z : T ⟶ (thickObj R I e W.t.G).left) (z' : T ⟶ (thickObj R I e W'.t.G).left)
    (hz₁ : z ≫ (fstG I e W.t.G).left ≫ W.m.φ = z' ≫ (fstG I e W'.t.G).left ≫ W'.m.φ)
    (hz₂ : z ≫ (fstG I e W.t.G).left ≫ W.t.G.hom = z' ≫ (fstG I e W'.t.G).left ≫ W'.t.G.hom) :
    z ≫ (W.P.U.gt e).pG.left ≫ W.φ = z' ≫ (W'.P.U.gt e).pG.left ≫ W'.φ ∧
      ∀ s, TorPt (W.P.U.gt e) z W.e s ↔ TorPt (W'.P.U.gt e) z' W'.e s := by
  letI := H.starRing
  have hs := specOf_id R
  have hQ := qkPullExists hL.globalFns
  have hfi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    by_contra h0
    exact not_isUnit_zero (hx ▸ hf x h0)
  obtain ⟨ψ, hφ, hψ, hact, -⟩ := ArcWit.uwIso W W'
  obtain ⟨bc, D'', hD₂, U'', mod'', oD'', mbc, hbc, hLG, -, hPU₂, xl₂, el₂, lin'', -⟩ :=
    ArcWit.uwMove h4.unifBaseChange h5 hadm W W' ψ hφ hact
  obtain ⟨wL₀, -, g₀, -, m₀, -, -⟩ := exists_iso_pair_of_eq hLG
  obtain ⟨hD₁, hlev, holin⟩ := h6.unifUniq R I hadm W.P.D D'' W.P.A W'.P.A W.t.G W.t.semi W.P.U U'' wL₀ g₀ m₀
  obtain ⟨xl₁, el₁⟩ := holin (𝓞 E) W.P.oD oD'' W.P.oA W'.P.oA W.t.act.toRingAct W.P.lin lin''
  have mR : IsMonHom (Iso.refl W.t.G).hom := by show IsMonHom (𝟙 _); infer_instance
  obtain ⟨bc₀, mbc₀, hbc₀⟩ := grpPullback_iso ((isGrpPullback_of_iso (Iso.refl W.t.G)).congr hs.symm rfl)
    (isGrpPullback_pullback W.t.G (specOf (RingHom.id R)))
  have hbc₀' : bc₀.hom.left ≫ pullback.fst W.t.G.hom (specOf (RingHom.id R)) = 𝟙 _ := hbc₀
  have hPU₁ := isPullUnif_of_uniq W.P.U U'' hD₁ wL₀ g₀ m₀ hlev bc₀ hbc₀'
  obtain ⟨he₁, w₁, e₁, hxe₁, -, d1, d2, d3, d4, d5, d6⟩ :=
    ArcWit.witMove h5 hQ hadm W U'' oD'' bc₀ hD₁ hPU₁ xl₁ el₁
  obtain ⟨he₂, w₂, e₂, hxe₂, -, d1', d2', d3', d4', d5', d6'⟩ :=
    ArcWit.witMove h5 hQ hadm W' U'' oD'' bc hD₂ hPU₂ xl₂ el₂
  have M₁ : Match a f u D''.toPre oD'' _ he₁ w₁ e₁ :=
    ⟨d1, d2, d3, d4, d5, fun F _ _ _ _ uF h1 h2 => (d6 F uF h1 h2).1⟩
  have M₂ : Match a f u D''.toPre oD'' _ he₂ w₂ e₂ :=
    ⟨d1', d2', d3', d4', d5', fun F _ _ _ _ uF h1 h2 => (d6' F uF h1 h2).1⟩
  obtain ⟨hφe, hee, -⟩ := GlobalTheory.MatchRigid.rigid hL h2 E H D l c W₀ O' b a R f u hfi D''.toPre oD'' _ _ he₁ he₂ w₁ w₂ e₁ e₂
    D''.tau_bimult M₁ M₂ (GlobalTheory.T.arcDatumMatch_length_symm_preimages E H D l c _ _ O' b a R f u hf hu' D''.toPre oD'' _ _ he₁ he₂ w₁ w₂ e₁ e₂ M₁ M₂)
    (fun F _ _ _ _ uF hF hu v hv q₀ q₁ q₂ hq₀ hy₁ hy₂ hg₁ hg₂ => by
      have hn : 1 ≤ l.M := le_trans (by norm_num) l.three_le
      have hσ : (l.M = l.A ∧ ∃ v', HEq (a.eta v) (a.etaA v') ∧ Y.oF.eta v = Y.oF.etaA v') ∨
          (l.M = l.M ∧ ∃ v' ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
            HEq (a.eta v) (a.eta v') ∧ Y.oF.eta v = Y.oF.eta v') := Or.inr ⟨rfl, v, hv, HEq.rfl, rfl⟩
      have hyF : (jFK (R := R) F ≫ y) ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ := by
        rw [Category.assoc, hy]
      have hσw : (Y.oF.eta v).left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w (Y.oF.eta v)
      have hmw : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.jQ ≫ pullback.fst _ _ := Y.m.cart.1.w
      have hc0 : ((jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ) ≫ Y.t.G.hom = (jFK (R := R) F ≫ jK R) ≫ χ := by
        simp only [Category.assoc]
        rw [hmw, reassoc_of% hσw]
        simpa only [Category.assoc, Model.j] using hyF
      have hz₀ := W.m.cart.1.lift_fst _ _ hc0
      have hz₀' := W.m.cart.1.lift_snd _ _ hc0
      let z₁ : TFK (R := R) F ⟶ (Over.pullback (jK R)).obj W.t.G :=
        Over.homMk (pullback.lift _ (jFK (R := R) F) hz₀') (pullback.lift_snd _ _ _)
      let x'' : TFK (R := R) F ⟶ W'.P.A.A := z₁ ≫ U''.gen.hom
      have hx₀ : x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) = W.m.cart.1.lift _ _ hc0 := by
        have hgi : U''.gen.hom.left ≫ U''.gen.inv.left = 𝟙 _ := by
          rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
        show (z₁.left ≫ U''.gen.hom.left) ≫ _ = _
        rw [Category.assoc, ← Category.assoc U''.gen.hom.left, hgi, Category.id_comp]
        exact pullback.lift_fst _ _ _
      have A1 := (d6 F uF hF hu).2 _ hyF l.M _ _ hσ q₀ q₁ x'' hq₀ hy₁ hg₁ (by
        rw [show x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) ≫ bc₀.hom.left ≫
            pullback.fst W.t.G.hom (specOf (RingHom.id R)) ≫ W.m.φ =
            (x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R)) ≫
              (bc₀.hom.left ≫ pullback.fst W.t.G.hom (specOf (RingHom.id R))) ≫ W.m.φ by
            simp only [Category.assoc], hx₀, hbc₀', Category.id_comp, hz₀])
      have A2 := (d6' F uF hF hu).2 _ hyF l.M _ _ hσ q₀ q₂ x'' hq₀ hy₂ hg₂ (by
        rw [show x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) ≫ bc.hom.left ≫
            pullback.fst W'.t.G.hom (specOf (RingHom.id R)) ≫ W'.m.φ =
            (x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R)) ≫
              (bc.hom.left ≫ pullback.fst W'.t.G.hom (specOf (RingHom.id R))) ≫ W'.m.φ by
            simp only [Category.assoc], hx₀, hbc, hφ, hz₀])
      exact GlobalTheory.TorsionMapInj.qkToAk_injective hL h2 R _ hadm D'' W'.P.A W.t.G W.t.semi U'' F l.M hn q₁ q₂ x'' A1 A2)
  subst hee
  have hzψ : z ≫ (fstG I e W.t.G).left ≫ ψ.hom.left = z' ≫ (fstG I e W'.t.G).left := by
    apply W'.m.cart.1.hom_ext
    · have hφ' : ψ.hom.left ≫ W'.m.cm.F = W.m.φ := hφ
      simp only [Category.assoc, hφ']; exact hz₁
    · simp only [Category.assoc, Over.w ψ.hom]; exact hz₂
  obtain ⟨a₁, b₁⟩ := pull_rel hPU₁ e W.e e₁.toEquiv hxe₁ z z (by rw [hbc₀']; exact congrArg _ (Category.comp_id _))
  obtain ⟨a₂, b₂⟩ := pull_rel hPU₂ e W'.e e₁.toEquiv hxe₂ z z' (by rw [hbc]; exact hzψ)
  refine ⟨?_, fun s => (b₁ s).symm.trans (b₂ s)⟩
  have k := congrArg (z ≫ (U''.gt e).pG.left ≫ ·) hφe
  simp only [Category.assoc] at k
  rw [← reassoc_of% a₁, ← reassoc_of% a₂]
  exact k
end GlobalTheory.SplitAtTrait
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
theorem bc_rel (hL : Laws) (h2 : Laws2) (h3 : Laws3) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {R R' : Type} [CommRing R]
    [IsDomain R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] {I : Ideal R} {I' : Ideal R'}
    (hR : AdmBase R I) (hR' : AdmBase R' I') {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X} {f' : O' →+* R'} {u' : R'}
    {χ' : Sp R' ⟶ Y.X} (hf : ∀ x, x ≠ 0 → IsUnit (f' x)) (hu : ¬ IsUnit u') (g : R →+* R') (hg : Function.Injective g)
    (hI : I.map g ≤ I') (e₁ : f' = g.comp f) (e₂ : u' = g u) (e₃ : χ' = spMap g ≫ χ) (W : ArcWit Y a I f u χ)
    (W' : ArcWit Y a I' f' u' χ') (y : Sp (FractionRing R') ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R' ≫ χ') (e : ℕ)
    {T : Scheme.{0}} (z' : T ⟶ (thickObj R' I' e W'.t.G).left) (z : T ⟶ (thickObj R I e W.t.G).left)
    (hz₁ : z' ≫ (fstG I' e W'.t.G).left ≫ W'.m.φ = z ≫ (fstG I e W.t.G).left ≫ W.m.φ)
    (hz₂ : z' ≫ (fstG I' e W'.t.G).left ≫ W'.t.G.hom ≫ spMap g = z ≫ (fstG I e W.t.G).left ≫ W.t.G.hom) :
    z' ≫ (W'.P.U.gt e).pG.left ≫ W'.φ = z ≫ (W.P.U.gt e).pG.left ≫ W.φ ∧
      ∀ s, TorPt (W'.P.U.gt e) z' W'.e s ↔ TorPt (W.P.U.gt e) z W.e s := by
  subst e₁ e₂ e₃
  obtain ⟨W₁, hD, bc, -, hPU, hm, hxe, -, hφ₁, -, -⟩ := ArcWit.baseChange h3.cubePull hL.polBaseChange
    h4.unifBaseChange h5 (qkPullExists hL.globalFns) polOActPull hR hR' W g hg hI
  obtain ⟨ψ, hφ, -⟩ := ArcWit.uwIso W' W₁
  let z₁ : T ⟶ (thickObj R' I' e W₁.t.G).left := z' ≫ ((Over.pullback (thick R' I' e)).map ψ.hom).left
  have k₀ : ((Over.pullback (thick R' I' e)).map ψ.hom).left ≫ (fstG I' e W₁.t.G).left =
      (fstG I' e W'.t.G).left ≫ ψ.hom.left := pullback.lift_fst _ _ _
  have k₁ : z₁ ≫ (fstG I' e W₁.t.G).left = z' ≫ (fstG I' e W'.t.G).left ≫ ψ.hom.left := by
    rw [← k₀]; exact Category.assoc _ _ _
  obtain ⟨a₁, b₁⟩ := same_rel hL h2 h4 h5 h6 hR' hf hu W' W₁ y hy e z' z₁
    (by rw [reassoc_of% k₁, hφ]) (by rw [reassoc_of% k₁, Over.w ψ.hom])
  obtain ⟨a₂, b₂⟩ := pull_rel hPU e W.e W₁.e.toEquiv hxe z₁ z (by
    apply W.m.cart.1.hom_ext
    · have hm' : bc.hom.left ≫ pullback.fst W.t.G.hom (specOf g) ≫ W.m.cm.F = W₁.m.φ := by
        rw [hm, Category.assoc]
      simp only [Category.assoc]
      rw [hm', reassoc_of% k₁, hφ]; exact hz₁
    · have w₁ : bc.hom.left ≫ pullback.snd W.t.G.hom (specOf g) = W₁.t.G.hom := Over.w bc.hom
      simp only [Category.assoc]
      rw [pullback.condition, reassoc_of% w₁, reassoc_of% k₁, reassoc_of% (Over.w ψ.hom)]; exact hz₂)
  refine ⟨?_, fun s => (b₁ s).trans (b₂ s)⟩
  rw [a₁, hφ₁, ← reassoc_of% a₂]
  simp only [Category.assoc]
end GlobalTheory.SplitAtTrait
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
set_option maxHeartbeats 1600000
theorem split_of_galois (hL : Laws) (h2 : Laws2) (h3 : Laws3) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {V R : Type}
    [CommRing V] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {I : Ideal R} (hR : AdmBase R I)
    (hI : I = IsLocalRing.maximalIdeal R) (f : O' →+* V) (u : V) (χ : Sp V ⟶ Y.X) (t : SAB H (Sp V))
    (m : SABMap t Y.t χ) (g : V →+* R) (hf : ∀ x, x ≠ 0 → IsUnit (g (f x))) (hu : ¬ IsUnit (g u))
    (W : ArcWit Y a I (g.comp f) (g u) (spMap g ≫ χ)) (y : Sp (FractionRing R) ⟶ Xo.XF c)
    (hy : y ≫ Y.j = jK R ≫ spMap g ≫ χ) (k : Type) [Field k] (p : V →+* k) [(I ^ (0 + 1)).IsMaximal]
    (α : k →+* R ⧸ I ^ (0 + 1)) (hα : α.comp p = (Ideal.Quotient.mk _).comp g)
    (hG : letI := Ideal.Quotient.field (I ^ (0 + 1)); letI := α.toAlgebra
      FiniteDimensional k (R ⧸ I ^ (0 + 1)) ∧ IsGalois k (R ⧸ I ^ (0 + 1)) ∧
        ∀ τ : (R ⧸ I ^ (0 + 1)) ≃ₐ[k] (R ⧸ I ^ (0 + 1)), ∃ σ : R ≃+* R, (∀ x, σ (g x) = g x) ∧
          ∀ x, Ideal.Quotient.mk _ (σ x) = τ (Ideal.Quotient.mk _ x)) :
    ∃ S : SplitExt (Sp k), S.IsGt ((Over.pullback (spMap p)).obj t.G) := by
  letI := Ideal.Quotient.field (I ^ (0 + 1))
  letI := α.toAlgebra
  obtain ⟨hfin, hgal, haut⟩ := hG
  obtain ⟨n, hn⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ m W.m
  have sq : thick R I 0 ≫ spMap g = spMap α ≫ spMap p :=
    (spMap_comp g _).symm.trans ((congrArg spMap hα.symm).trans (spMap_comp p α))
  have sq' : thick R I 0 ≫ spMap (g.comp f) = spMap α ≫ spMap (p.comp f) := by
    rw [spMap_comp, spMap_comp, reassoc_of% sq]
  have gG : IsGrpPullback (thickObj R I 0 W.t.G) t.G (spMap α ≫ spMap p) ((fstG I 0 W.t.G).left ≫ n.φ) :=
    ((isGrpPullback_pullback W.t.G (thick R I 0)).comp n.cart).congr sq rfl
  have gB : IsGrpPullback (thickObj R I 0 W.P.D.toPre.P.A) a.D₀.P.A (spMap α ≫ spMap (p.comp f))
      (pullback.fst W.P.D.toPre.P.A.hom (thick R I 0) ≫ W.φ) :=
    ((isGrpPullback_pullback W.P.D.toPre.P.A (thick R I 0)).comp W.spec.1).congr sq' rfl
  obtain ⟨φG, G₁, G₂⟩ : ∃ φG : (thickObj R I 0 W.t.G).left ⟶ ((Over.pullback (spMap p)).obj t.G).left,
      φG ≫ pullback.fst t.G.hom (spMap p) = (fstG I 0 W.t.G).left ≫ n.φ ∧
      φG ≫ ((Over.pullback (spMap p)).obj t.G).hom = (thickObj R I 0 W.t.G).hom ≫ spMap α :=
    ⟨pullback.lift _ _ (gG.1.w.trans (Category.assoc _ _ _).symm), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨φB, B₁, B₂⟩ : ∃ φB : (thickObj R I 0 W.P.D.toPre.P.A).left ⟶
      ((Over.pullback (spMap (p.comp f))).obj a.D₀.P.A).left,
      φB ≫ pullback.fst a.D₀.P.A.hom (spMap (p.comp f)) = pullback.fst W.P.D.toPre.P.A.hom (thick R I 0) ≫ W.φ ∧
      φB ≫ ((Over.pullback (spMap (p.comp f))).obj a.D₀.P.A).hom =
        (thickObj R I 0 W.P.D.toPre.P.A).hom ≫ spMap α :=
    ⟨pullback.lift _ _ (gB.1.w.trans (Category.assoc _ _ _).symm), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have haff := (W.P.U.gt 0).q_affine
  refine GlobalTheory.T.exists_splitTorusExtension_descent_galois_invariant k (R ⧸ I ^ (0 + 1)) ((Over.pullback (spMap p)).obj t.G)
    ((Over.pullback (spMap (p.comp f))).obj a.D₀.P.A) (GlobalTheory.isAbelianScheme_pullback_obj _ _ a.D₀.P.isAb)
    (thickObj R I 0 W.t.G) (thickObj R I 0 W.P.D.toPre.P.A) W.P.D.toPre.X φG φB
    ((isGrpPullback_pullback t.G (spMap p)).cancel (gG.congr rfl G₁.symm) G₂)
    ((isGrpPullback_pullback a.D₀.P.A (spMap (p.comp f))).cancel (gB.congr rfl B₁.symm) B₂)
    (W.P.U.gt 0).q (W.P.U.gt 0).i (W.P.U.gt 0).q_hom (W.P.U.gt 0).q_flat (W.P.U.gt 0).q_surj inferInstance
    (W.P.U.gt 0).i_hom (W.P.U.gt 0).isKernel (fun τ s s₁ s₂ => ?_)
  obtain ⟨σ, σ₁, σ₂⟩ := haut τ
  have σg : (σ : R →+* R).comp g = g := RingHom.ext σ₁
  have σI : I.map (σ : R →+* R) ≤ I := by
    rw [hI, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (map_mem_nonunits_iff (σ : R →+* R) x).2 hx
  have σt : thick R I 0 ≫ spMap (σ : R →+* R) = spMap (τ : _ →+* _) ≫ thick R I 0 :=
    (spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext σ₂)).trans (spMap_comp _ _))
  have τα : spMap (τ : _ →+* _) ≫ spMap α = spMap α :=
    (spMap_comp _ _).symm.trans (congrArg spMap (RingHom.ext τ.commutes))
  have c₀ : (fstG I 0 W.t.G).left ≫ W.t.G.hom = (thickObj R I 0 W.t.G).hom ≫ thick R I 0 := pullback.condition
  have rel := fun (T : Scheme.{0}) (z : T ⟶ (thickObj R I 0 W.t.G).left) =>
    bc_rel hL h2 h3 h4 h5 h6 hR hR hf hu (σ : R →+* R) σ.injective σI
      (by rw [← RingHom.comp_assoc, σg]) (σ₁ u).symm (by rw [← Category.assoc, ← spMap_comp, σg]) W W y hy 0 z (z ≫ s)
      (by rw [hn, ← reassoc_of% G₁, Category.assoc, reassoc_of% s₁])
      (by rw [reassoc_of% c₀, σt, c₀, Category.assoc, reassoc_of% s₂])
  have pq : (W.P.U.gt 0).pG.left = (W.P.U.gt 0).q.left ≫ pullback.fst W.P.D.toPre.P.A.hom (thick R I 0) := rfl
  constructor
  · apply pullback.hom_ext
    · have r₁ := (rel _ (𝟙 _)).1
      rw [Category.id_comp, Category.id_comp, pq] at r₁
      simp only [Category.assoc] at r₁ ⊢
      rw [B₁]; exact r₁.symm
    · have wq : (W.P.U.gt 0).q.left ≫ (thickObj R I 0 W.P.D.toPre.P.A).hom = (thickObj R I 0 W.t.G).hom :=
        Over.w _
      have B₂' : φB ≫ pullback.snd a.D₀.P.A.hom (spMap (p.comp f)) =
        (thickObj R I 0 W.P.D.toPre.P.A).hom ≫ spMap α := B₂
      simp only [Category.assoc]
      rw [B₂', reassoc_of% wq, reassoc_of% s₂, τα]
  · obtain ⟨τ₁, k₁, k₂⟩ := ((rel _ (W.P.U.gt 0).i.left).2 (fun x => (charUnit _ _ (W.e x)).val)).1
      ⟨𝟙 _, Category.id_comp _, fun x => by rw [Scheme.Hom.id_appTop]; rfl⟩
    rw [← k₁]
    congr 1
    have wi : (W.P.U.gt 0).i.left ≫ (thickObj R I 0 W.t.G).hom = (splitTorus _ W.P.D.toPre.X).hom := Over.w _
    refine torus_ext _ _ ?_ fun x => ?_
    · rw [GlobalTheory.SplitTorus.bcMap_hom, ← wi, reassoc_of% k₁, s₂, Category.assoc]
    · obtain ⟨x, rfl⟩ := W.e.surjective x
      refine Eq.trans ?_ (k₂ x).symm
      beta_reduce
      rw [GlobalTheory.SplitTorus.charUnit_val, GlobalTheory.SplitTorus.bcMap_appTop_chi]
end GlobalTheory.SplitAtTrait
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
namespace GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
theorem splitOver_of_hasArcData : Laws → Laws2 → Laws3 → Laws4 → Laws5 → Laws6 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDvr V → ∀ (f : O' →+* V) (u : V), (∀ x, x ≠ 0 → IsUnit (f x)) → ¬ IsUnit u → ∀ (χ : Sp V ⟶ Y.X) (y : Sp (FractionRing V) ⟶ Xo.XF c), y ≫ Y.j = jK V ≫ χ → ∀ (t : SAB H (Sp V)) (_ : SABMap t Y.t χ) (V' : Type) [CommRing V'] [IsDomain V'] [IsLocalRing V'], CDvr V' → ∀ g : V →+* V', Function.Injective g → g.Finite → Y.HasArcData a (IsLocalRing.maximalIdeal V') (g.comp f) (g u) (spMap g ≫ χ) → SplitOver t.G (IsLocalRing.maximalIdeal V) := by
  intro hL h2 h3 h4 h5 h6 E _ _ _ H D l Xo c W₀ Y O' _ _ _ b a V _ _ _ hV f u hf hu χ y hy t m V' _ _ _ hV' g hg hfin hA
  obtain ⟨W'⟩ := (Y.hasArcData_iff a _ _ _ _).1 hA
  obtain ⟨R, _, _, _, j, hR, hj, hjI, hgI, hG⟩ := GlobalTheory.T.exists_completeDVR_residue_galois_automorphisms V V' hV hV'
    (fun n hn => by rw [← map_natCast f]; exact hf _ (Nat.cast_ne_zero.2 hn)) g hg hfin
  have := hR.1
  have := hV'.1
  have aR : AdmBase R (IsLocalRing.maximalIdeal R) := ⟨inferInstance, inferInstance, inferInstance, hR.2.1⟩
  have aV : AdmBase V' (IsLocalRing.maximalIdeal V') := ⟨inferInstance, inferInstance, inferInstance, hV'.2.1⟩
  obtain ⟨W₁, -⟩ := ArcWit.baseChange h3.cubePull hL.polBaseChange h4.unifBaseChange h5 (qkPullExists hL.globalFns)
    polOActPull aV aR W' j hj hjI
  have W : ArcWit Y a (IsLocalRing.maximalIdeal R) ((j.comp g).comp f) ((j.comp g) u) (spMap (j.comp g) ≫ χ) := by
    rw [spMap_comp, Category.assoc]; exact W₁
  let gam : FractionRing V →+* FractionRing R :=
    IsFractionRing.lift (g := (algebraMap R (FractionRing R)).comp (j.comp g))
      ((IsFractionRing.injective R _).comp (hj.comp hg))
  have hgam : ∀ r, gam (algebraMap V _ r) = algebraMap R _ (j.comp g r) := fun r => IsFractionRing.lift_algebraMap _ r
  have sq : spMap gam ≫ jK V = jK R ≫ spMap (j.comp g) :=
    (spMap_comp _ gam).symm.trans ((congrArg spMap (RingHom.ext hgam)).trans (spMap_comp (j.comp g) _))
  have hp : IsLocalRing.maximalIdeal R ^ (0 + 1) = IsLocalRing.maximalIdeal R := pow_one _
  haveI : (IsLocalRing.maximalIdeal R ^ (0 + 1)).IsMaximal := by rw [hp]; infer_instance
  letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal V)
  letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal R ^ (0 + 1))
  let α : V ⧸ IsLocalRing.maximalIdeal V →+* R ⧸ IsLocalRing.maximalIdeal R ^ (0 + 1) :=
    Ideal.quotientMap _ (j.comp g) (by rw [hp]; exact Ideal.map_le_iff_le_comap.1 hgI)
  letI := α.toAlgebra
  have hG' := hG (V ⧸ IsLocalRing.maximalIdeal V) (R ⧸ IsLocalRing.maximalIdeal R ^ (0 + 1)) (Ideal.Quotient.mk _)
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (fun _ => rfl)
  exact split_of_galois hL h2 h3 h4 h5 h6 aR rfl f u χ t m (j.comp g) (fun x hx => (hf x hx).map _)
    (Ideal.map_le_iff_le_comap.1 hgI hu) W (spMap gam ≫ y) (by rw [Category.assoc, hy, reassoc_of% sq])
    (V ⧸ IsLocalRing.maximalIdeal V) (Ideal.Quotient.mk _) α (Ideal.quotientMap_comp_mk _) hG'
end GlobalTheory.SplitAtTrait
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
set_option maxHeartbeats 1000000
theorem solution : Laws → Laws2 → Laws3 → Laws4 → Laws5 → Laws6 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDvr V → ∀ (f : O' →+* V) (u : V), (∀ x, x ≠ 0 → IsUnit (f x)) → ¬ IsUnit u → ∀ (χ : Sp V ⟶ Y.X) (y : Sp (FractionRing V) ⟶ Xo.XF c), y ≫ Y.j = jK V ≫ χ → ∀ (t : SAB H (Sp V)) (_ : SABMap t Y.t χ) (V' : Type) [CommRing V'] [IsDomain V'] [IsLocalRing V'], CDvr V' → ∀ g : V →+* V', Function.Injective g → g.Finite → Y.HasArcData a (IsLocalRing.maximalIdeal V') (g.comp f) (g u) (spMap g ≫ χ) → SplitOver t.G (IsLocalRing.maximalIdeal V) := by
  first | exact @GlobalTheory.SplitAtTrait.splitOver_of_hasArcData | exact GlobalTheory.SplitAtTrait.splitOver_of_hasArcData | (intros; apply GlobalTheory.SplitAtTrait.splitOver_of_hasArcData <;> assumption)
