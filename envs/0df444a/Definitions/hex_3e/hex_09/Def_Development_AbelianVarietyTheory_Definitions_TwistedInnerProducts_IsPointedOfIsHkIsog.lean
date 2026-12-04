-- Prove2me | Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:27.917967+00:00
-- url     : https://prove2.me/theorems/3e09e967-fdc0-5572-850a-1688be4baa00
-- title:
--   Is Pointed Of Is Hk Isog
-- statement:
--   Definitions and structural lemmas for Is Pointed Of Is Hk Isog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsPointedOfIsHkIsog.lean

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_b9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobal
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Theorems.hex_e0.hex_dd.Thm_GlobalTheory_MulSplit_translPt_eq
import Theorems.hex_e4.hex_d5.Thm_GlobalTheory_MulSplit_translT_one
import Theorems.hex_c3.hex_8f.Thm_GlobalTheory_NoBasePoint_translPt_eq
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_ThetaAct_translT_one
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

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
namespace GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section General
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
section Kernel
variable {A} {T : Over S}
theorem translT_mul (a b : T ⟶ A) : translT A (a * b) = translT A b ≫ translT A a := by
  have h := lift_transl (fst T A) (translPt A b) a
  rw [translT, translT, translT] at *
  rw [h, translPt_eq, translPt_eq, MonObj.comp_mul, _root_.mul_assoc]
theorem translT_one : translT A (1 : T ⟶ A) = 𝟙 _ := by
  rw [translT, translPt_eq, MonObj.comp_one, _root_.one_mul, lift_fst_snd]
variable (A) in

def transKer {Z : Scheme.{0}} (Ψ : (T ⊗ A).left ⟶ Z) : Subgroup (T ⟶ A) where
  carrier := {c | (translT A c).left ≫ Ψ = Ψ}
  one_mem' := by
    show _ ≫ Ψ = Ψ
    rw [translT_one]
    exact Category.id_comp _
  mul_mem' := fun {a b} (ha : _ ≫ Ψ = Ψ) (hb : _ ≫ Ψ = Ψ) => by
    show _ ≫ Ψ = Ψ
    rw [translT_mul, Over.comp_left, Category.assoc, ha, hb]
  inv_mem' := fun {a} (ha : _ ≫ Ψ = Ψ) => by
    show _ ≫ Ψ = Ψ
    conv_lhs => rw [← ha]
    rw [← Category.assoc, ← Over.comp_left, ← translT_mul, mul_inv_cancel, translT_one]
    exact Category.id_comp _
end Kernel
def IsRepsModTors {G : Type} [Group G] (C : Subgroup G) (p : ℕ) {n : ℕ} (r : Fin n → G) : Prop :=
  (∀ i, r i ∈ C) ∧ ∀ c ∈ C, ∃! i, (c * (r i)⁻¹) ^ p = 1
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
abbrev isoφ : Fin 2 → ((Over.mk x ⊗ A).left ⟶ A.left) :=
  ![(snd (Over.mk x) A).left, Ψ ≫ (snd (Over.mk x') A).left]
abbrev isoLB : LB (Over.mk x ⊗ A).left := LB.LinComb L.L (isoφ A Ψ) ![k, -1]
def IsPointed : Prop :=
  Ψ ≫ (fst (Over.mk x') A).left = (fst (Over.mk x) A).left ∧
    (ptSecT A (1 : Over.mk x ⟶ A)).left ≫ Ψ = (ptSecT A (1 : Over.mk x' ⟶ A)).left
def IsRigIso (β : LB.Gen (isoLB A L Ψ k)) : Prop :=
  IsPointed A Ψ ∧ β.IsGen ∧
    LB.Gen.Corr L.L _ _ _ _ (LB.pullGen L.L _ _ β (ptSecT A (1 : Over.mk x ⟶ A)).left)
      (LB.mulGen L.L (Y := Y) _ _ _ _ (rigT A L.L L.rig (Over.mk x) k) (rigT A L.L L.rig (Over.mk x') (-1)))
def IsCarried (β : LB.Gen (isoLB A L Ψ k)) (s' : LB.Sec (LPow A L.L 1 (Over.mk x')))
    (t : LB.Sec (LPow A L.L k (Over.mk x))) : Prop :=
  GeneratorPullback.SecRel L.L (fun _ : Fin 1 => (snd (Over.mk x) A).left) (fun _ => k) t
    (fun _ : Fin 1 => (snd (Over.mk x') A).left) (fun _ => 1) s' Ψ (isoφ A Ψ) ![k, -1] β
def IsDescLift (β : LB.Gen (isoLB A L Ψ k)) (U : ThetaGrp A L.L k (Over.mk x)) : Prop :=
  U.pt ∈ transKer A Ψ ∧
    LB.Gen.Corr L.L _ _ _ _ U.φ
      (LB.mulGen L.L _ _ _ _ β (LB.invGen L.L _ _ (LB.pullGen L.L _ _ β (translT A U.pt).left)))
def IsMulPull (N : ℕ) {T : Over S} (s : LB.Sec (LPow A L.L 1 T)) (s₁ : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)) : Prop :=
  ∃ (α₀ : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, (mulA A N).left] ![(N : ℤ) ^ 2, -1]))
    (α : LB.Gen (LB.LinComb L.L (K := Fin 2) ![(snd T A).left, (snd T A ^ N).left] ![(N : ℤ) ^ 2, -1])),
    α₀.IsGen ∧ IsNormMul A L.L L.rig N α₀ ∧
    LB.Gen.Corr L.L _ _ _ _ α (LB.pullGen L.L _ _ α₀ (snd T A).left) ∧
    IsTwistPull A L.L (mulT A T N) (snd T A ^ N) (lift_snd _ _) ((N : ℤ) ^ 2) 1 α s s₁
def IsThetaTrace (p : ℕ) (s : LB.Sec (LPow A L.L 1 (Over.mk x))) (s' : LB.Sec (LPow A L.L 1 (Over.mk x'))) : Prop :=
  ∃ (β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))) (s₁ t : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x)))
    (n : ℕ) (U : Fin n → ThetaGrp A L.L ((p : ℤ) ^ 2) (Over.mk x))
    (F : Fin n → LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x))),
    IsRigIso A L Ψ _ β ∧ IsMulPull A L p s s₁ ∧ IsCarried A L Ψ _ β s' t ∧
    IsRepsModTors (transKer A Ψ) p (fun i => (U i).pt) ∧ (∀ i, IsDescLift A L Ψ _ β (U i)) ∧
    (∀ i, IsActOf A L.L _ (U i) s₁ (F i)) ∧ ∀ j, t.f j = ∑ i, (F i).f j
def IsThetaTraceSym [IsCommMonObj A] (p : ℕ) (s : LB.Sec (LPow A L.L 1 (Over.mk x)))
    (s' : LB.Sec (LPow A L.L 1 (Over.mk x'))) : Prop :=
  ∃ (β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))) (t : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x)))
    (n : ℕ) (r : Fin n → (Over.mk x ⟶ A)) (F : Fin n → LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x))),
    IsRigIso A L Ψ _ β ∧ IsCarried A L Ψ _ β s' t ∧ IsRepsModTors (transKer A Ψ) p r ∧
    (∀ i, IsVtOver A L p (· = r i) s (r i ^ p) (F i)) ∧ ∀ j, t.f j = ∑ i, (F i).f j
abbrev sv {a : ℤ} {T : Over S} (s : LB.Sec (LPow A L.L a T)) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z)
    (J : (Z ⟶ A.left) → L.L.ι) : Z.presheaf.stalk z :=
  sval (L := L.L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => a) s r z J
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
theorem IsCarried.val (h : IsCarried A L Ψ k β s' t) {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) {J}
    (hJ : Good L.L z J) : sv A L t r z J = sv A L s' (r ≫ Ψ) z J * (val β r z J).val :=
  (secRel_iff L.isLB _ _ t _ _ s' Ψ _ _ β).1 h Z r z J hJ
abbrev uv {T : Over S} (U : ThetaGrp A L.L k T) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z)
    (J : (Z ⟶ A.left) → L.L.ι) : (Z.presheaf.stalk z)ˣ :=
  val (L := L.L) (φ := ![(snd T A).left, (translPt A U.pt).left]) (ε := ![k, -k]) U.φ r z J
theorem val_desc (c : Over.mk x ⟶ A) {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) {J}
    (hJ : Good L.L z J) :
    val (LB.mulGen L.L _ _ _ _ β (LB.invGen L.L _ _ (LB.pullGen L.L _ _ β (translT A c).left))) r z J =
      val β r z J * (val β (r ≫ (translT A c).left) z J)⁻¹ := by
  rw [val_mul hJ, val_inv, val_pull hJ]
theorem IsDescLift.val (h : IsDescLift A L Ψ k β U) {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) {J}
    (hJ : Good L.L z J) : uv U r z J = val β r z J * (val β (r ≫ (translT A U.pt).left) z J)⁻¹ :=
  (val_corr hJ h.2 r).trans (val_desc _ r z hJ)
end General
section Hecke
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
def thetaTransport (p : ℕ) : Transport Xo c :=
  fun _ _ _ _ _ _ Ψ s s' => IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ p s s'
def hkTr (p : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (y z : FrPt Xo c Ω)
    (ψ : pullback Xo.univ.t.G.hom y.x ⟶ pullback Xo.univ.t.G.hom z.x) : Prop :=
  IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x ψ) p y.s z.s
def hkTrSym (p : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (y z : FrPt Xo c Ω)
    (ψ : pullback Xo.univ.t.G.hom y.x ⟶ pullback Xo.univ.t.G.hom z.x) : Prop :=
  IsThetaTraceSym Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x ψ) p y.s z.s
variable {Xo c}
section Isog
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} {x x' : Sp Ω ⟶ Xo.X}
  {C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)} {ψ : pullback Xo.univ.t.G.hom x ⟶ pullback Xo.univ.t.G.hom x'}
  {ψp : (Over.mk x ⟶ Xo.univ.t.G) →* (Over.mk x' ⟶ Xo.univ.t.G)}
end Isog
example : IsRepsModTors (⊤ : Subgroup ℤˣ) 3 ![1, -1] := by
  refine ⟨fun _ => trivial, fun c _ => ?_⟩
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
example (P : Ideal (𝓞 E)) (p i : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω)
    (C : hkKer (Xo := Xo) P p i Ω y) (z : FrPt Xo c Ω) : Prop := hkRelFr P p i (hkTr Xo c p) Ω y C z
end Hecke
end GlobalTheory.ThetaTrace


