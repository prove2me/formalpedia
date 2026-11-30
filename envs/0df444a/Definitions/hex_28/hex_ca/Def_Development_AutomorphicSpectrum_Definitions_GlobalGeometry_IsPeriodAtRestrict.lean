-- Prove2me | Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:06.867249+00:00
-- url     : https://prove2.me/theorems/28ca8433-8bf3-439e-b1c1-679fb8513c56
-- title:
--   Is Period At Restrict
-- statement:
--   Definitions and structural lemmas for Is Period At Restrict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsPeriodAtRestrict.lean

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_6a.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_isIso_198fefcc3791
import Theorems.hex_48.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_ne_bot_7ada83aaef25
import Theorems.hex_c4.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_saturated_8bd83e99b028
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
structure CptOrigin (Y : Model Xo c β) (S₀ : Finset ℕ) (Dc : ComponentData II (CMType H) K J Ω W)
    (Hd : HodgeData Dc) where

  𝔐 : HodgeCpt Y S₀ Dc.y

  deg : ℕ
  cover : 𝔐.IsCover deg

  bg : CMType H → CMType H ⊕ CMType H

  sm : CMType H → CMType H ⊕ CMType H
  side : (bg = Sum.inl ∧ sm = Sum.inr ∧ Dc.j = D.p) ∨ (bg = Sum.inr ∧ sm = Sum.inl ∧ Dc.j = D.q)
  N_eq : Dc.N = D.p + D.q

  i : ∀ τ, W τ →ₗ[Ω] 𝔐.Li
  i_inj : ∀ τ, Function.Injective (i τ)
  i_range : ∀ τ, LinearMap.range (i τ) = 𝔐.Vgen (bg τ) ⊔ 𝔐.Vgen (sm τ)
  F_eq : ∀ τ, Hd.F τ = (𝔐.Vgen (bg τ)).comap (i τ)
  lat : ∀ τ, (Lat.comap (fun p => 𝔐.V (bg τ) p ⊔ 𝔐.V (sm τ) p) (i τ)).IsChartOf (segreCoord Dc.y) (Dc.W τ).lat
  bd : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) w, CoordsAt 𝔐.ξ Dc.y z w → (w ∈ Dc.Bd ↔ ¬ 𝔐.Interior z)
  metric : ∀ τ a (z : Spec (CommRingCat.of ℂ) ⟶ 𝔐.X) w, CoordsAt 𝔐.ξ Dc.y z w → 𝔐.Interior z →
    InFrameDomain Dc.y ((Dc.h τ).chart a) ((Dc.h τ).fr a) w →
      𝔐.M.GramAt 𝔐.t.PP.L z (fun k => i τ ((Dc.h τ).b a k)) ((Dc.h τ).gram a w)
  S_disj : Disjoint Dc.S S₀
  R_ge : ∀ p ∈ Dc.S, 4 ≤ 𝔐.R p
  tors : ∀ p ∈ Dc.S, FullTorsion 𝔐.t.G 𝔐.ξ (p ^ 𝔐.R p)
  ht_vb : ∀ p ∈ Dc.S, ∀ s, (𝔐.HT p s).IsVBOn {q | ∀ r : ℕ, r.Prime → r ≠ p → ¬ InFibre 𝔐.ξ r q} (labelRk D s)
    (𝔐.Vgen s)
  vert : ∀ p ∈ Dc.S, ∀ q : Cpt 𝔐.ξ, InFibre 𝔐.ξ p q → ∀ ch, InChart 𝔐.ξ (segreCoord Dc.y) ch q →
    ∀ (b b' : ∀ τ, Fin (labelRk D (sm τ)) → 𝔐.Li)
      (T : ∀ τ, Matrix (Fin (labelRk D (sm τ))) (Fin (labelRk D (sm τ))) Ω),
      (∀ τ, (𝔐.V (sm τ)).IsFrameAt (b τ) q) → (∀ τ, (𝔐.HT p (sm τ)).IsFrameAt (b' τ) q) →
      (∀ τ k, b' τ k = ∑ k', T τ k' k • b τ k') →
        unitAt 𝔐.ξ q ((∏ τ, (T τ).det) / (MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p) *
          chartMono Dc.y ch (-Dc.vdeg p)))
section Ranks
variable {Y : Model Xo c β} {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc}
  (Or : CptOrigin Y S₀ Dc Hd)
end Ranks
namespace Origin
open GroundTheory.Heights₂.Heights.NineStatements
section Period
variable {Ψ : Type} [Fintype Ψ] {V : Ψ → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module Ω (V τ)]
  {Dc : ComponentData II Ψ K J Ω V} {T T' : Set ((Σ k, J k) → ℂ)} {O' Lt : Type} [CommRing O'] [AddCommGroup Lt]
  [Module O' Lt]
def IsPeriodAt (C : CuspDataOn Dc T O' Lt) (w : (Σ k, J k) → ℂ) {g : ℕ} (P : Lt → Fin g → ℂ)
    (Hm : Matrix (Fin g) (Fin g) ℂ) (B : O' → Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ (a : O') v, P (a • v) = (B a).mulVec (P v)) ∧
  (∀ v, C.normSq w v = (P v ⬝ᵥ Hm.mulVec (star (P v))).re) ∧
  (∀ v v', ((C.form v v' : ℤ) : ℝ) = (P v ⬝ᵥ Hm.mulVec (star (P v'))).im) ∧
  ∃ pr : Ψ → (Fin g → ℂ) → Fin g → ℂ,
    (∀ τ x, (∀ a, (B a).mulVec (pr τ x) = C.emb τ a • pr τ x) ∧
      ∀ x', (∀ a, (B a).mulVec x' = C.emb τ a • x') → (x - pr τ x) ⬝ᵥ Hm.mulVec (star x') = 0) ∧
    ∀ τ v v', star (C.lie w τ v) ⬝ᵥ C.lie w τ v' = pr τ (P v') ⬝ᵥ Hm.mulVec (star (pr τ (P v)))
end Period
section Plane
open Line GaussianInt
variable (II) (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
def planeData : CuspDataOn (lineData II hII) (lineData II hII).Xo GaussianInt (GaussianInt × GaussianInt) where
  rank := 4
  basis := planeBasis
  form := -planeForm
  alt v := neg_eq_zero.2 ((planeCusp II hII).alt v)
  unimod := by
    have h : IsUnit (Matrix.of fun a b => planeForm (planeBasis a) (planeBasis b)).det := (planeCusp II hII).unimod
    have e : (Matrix.of fun a b => (-planeForm) (planeBasis a) (planeBasis b)) =
        -(Matrix.of fun a b => planeForm (planeBasis a) (planeBasis b)) := by ext a b; simp
    rw [e, Matrix.det_neg]
    exact (isUnit_one.neg.pow _).mul h
  emb _ := toComplex
  normSq := (planeCusp II hII).normSq
  normSq_pos := (planeCusp II hII).normSq_pos
  form_le z hz v w := by
    have h : ((planeForm v w : ℤ) : ℝ) ^ 2 ≤ _ := (planeCusp II hII).form_le z hz v w
    simpa using h
  lie _ _ v _ := (1 + Complex.I) * planeLie v
  lie_add _ _ v w := by funext c; simp [planeLie_add, mul_add]
  lie_smul _ _ a v := by funext c; simp [planeLie_smul]; ring
  lie_le _ _ v := by
    simp only [Finset.univ_unique, Finset.sum_singleton, Complex.sq_norm]
    show ∑ _c : Fin 1, Complex.normSq ((1 + Complex.I) * planeLie v) ≤
      Complex.normSq (toComplex v.1) + Complex.normSq (toComplex v.2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, map_mul, Complex.normSq_apply,
      Complex.normSq_apply, planeLie_re, planeLie_im, normSq_toComplex, normSq_toComplex]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg ((v.1.re : ℝ) + v.2.im), sq_nonneg ((v.1.im : ℝ) - v.2.re)]
  inj _ _ _ I hI ρ v hv hli := by
    have hne : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have hI' : IsIsoSub planeForm I := fun x hx y hy => by simpa using hI x hx y hy
    have := (planeLie_linInd (T := Fin 1) ⟨0, by decide⟩ hI' ρ v hv hli).units_smul fun _ => Units.mk0 _ hne
    exact this
  torus _ _ _ _ := ⟨rfl, rfl⟩
def planePer (v : GaussianInt × GaussianInt) : Fin 2 → ℂ :=
  ![toComplex v.1 + Complex.I * toComplex v.2, star (toComplex v.1 - Complex.I * toComplex v.2)]
example : planeLine ≠ ⊥ ∧ IsSaturated planeLine ∧ IsIsoSub (planeData II hII).form planeLine :=
  ⟨planeLine_ne_bot, planeLine_saturated, fun x hx y hy => by
    show (-planeForm) x y = 0
    simpa using planeLine_isIso x hx y hy⟩
end Plane
end Origin
section Comparison₂
open GroundTheory.Heights₂.Heights.NineStatements
variable {Y : Model Xo c β} {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc}
  (Or : CptOrigin Y S₀ Dc Hd) {T T' : Set ((Σ k, J k) → ℂ)} {O' Lt : Type} [CommRing O'] [AddCommGroup Lt]
  [Module O' Lt]
def CptOrigin.CuspTieAt (e : 𝓞 E ≃+* O') (C : CuspDataOn Dc T O' Lt) (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X)
    (w : (Σ k, J k) → ℂ) : Prop :=
  ∃ (A : Over (Sp ℂ)) (_ : GrpObj A) (φ : A.left ⟶ Or.𝔐.t.G.left) (g : ℕ)
    (u : HolUnif A (Or.𝔐.t.PP.L.pull φ) g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ)
    (B : O' → Matrix (Fin g) (Fin g) ℂ) (α : Lt ≃+ u.Λ),
    IsGrpPullback A Or.𝔐.t.G z φ ∧ u.IsAH Hm χ ∧
    (∀ a x, (u.ex ((B (e a)).mulVec x)).left ≫ φ = (u.ex x).left ≫ φ ≫ (Or.𝔐.t.act.act a).left) ∧
    (∀ τ a, ValAt Or.𝔐.ξ z (Or.𝔐.emb (Or.sm τ) a) (C.emb τ (e a))) ∧
    Origin.IsPeriodAt C w (fun v => (α v : Fin g → ℂ)) Hm B
def CptOrigin.CuspTieOn (e : 𝓞 E ≃+* O') (C : CuspDataOn Dc T O' Lt) : Prop :=
  ∀ (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X) w, CoordsAt Or.𝔐.ξ Dc.y z w → Or.𝔐.Interior z → w ∈ T →
    Or.CuspTieAt e C z w
def CptOrigin.FamTie (F : CuspFamily Dc) : Prop :=
  ∃ e : ∀ a, 𝓞 E ≃+* F.O a, ∀ (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X) w, CoordsAt Or.𝔐.ξ Dc.y z w →
    Or.𝔐.Interior z → Or.CuspTieAt (e (F.comp w)) (F.cusp (F.comp w)) z w
def CptOrigin.IsFibreWeight (U : ((Σ k, J k) → ℂ) → ℝ) : Prop :=
  ∀ (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X) w, CoordsAt Or.𝔐.ξ Dc.y z w → Or.𝔐.Interior z →
    ∃ (T : Set ((Σ k, J k) → ℂ)) (O₁ : Type) (_ : CommRing O₁) (L₁ : Type) (_ : AddCommGroup L₁) (_ : Module O₁ L₁)
      (e : 𝓞 E ≃+* O₁) (C : CuspDataOn Dc T O₁ L₁), Or.CuspTieAt e C z w ∧ U w = C.cuspWeight w
def CptOrigin.CuspTie (Cd : CuspData Dc O' Lt) : Prop := Or.IsFibreWeight Cd.cuspWeight
variable {Or}
end Comparison₂
end GlobalTheory.CompanionTheory.Ar


