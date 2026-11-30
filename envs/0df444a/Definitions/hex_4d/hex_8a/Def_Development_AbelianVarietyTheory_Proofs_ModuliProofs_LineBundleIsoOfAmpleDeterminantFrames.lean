-- Prove2me | Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:09:43.891928+00:00
-- url     : https://prove2.me/theorems/4d8a720b-07a7-58c2-a84a-f9b87e1766e3
-- title:
--   Line Bundle Iso Of Ample Determinant Frames
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Of Ample Determinant Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LineBundleIsoOfAmpleDeterminantFrames.lean

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.FrameCmp
def ev {Y : Scheme.{0}} {R : Type} [CommRing R] (τ : Y ⟶ Sp R) (y : Y) : R →+* Y.presheaf.stalk y :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ τ.appTop ≫ Y.presheaf.germ ⊤ y trivial).hom
theorem ev_comp {Y : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R'] (τ : Y ⟶ Sp R') (y : Y) (φ : R →+* R') (a : R) :
    ev (τ ≫ spMap φ) y a = ev τ y (φ a) := by
  have e := congrArg (fun q => q.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e
  simp only [ev, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [e]
structure Probes (Z : Scheme.{0}) where

  I : Type 1

  Y : I → Scheme.{0}

  y : ∀ p, Y p

  β : ∀ p, Y p ⟶ Z
variable {Z : Scheme.{0}} (P : Probes Z)
abbrev Probes.F : Type 1 := ∀ p : P.I, (P.Y p).presheaf.stalk (P.y p)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
def Rel (x : Sp R ⟶ Z) (b' : Fin m → P.F) (M : Matrix (Fin m) (Fin n) R) (b : Fin n → P.F) : Prop :=
  ∀ (p : P.I) (τ : P.Y p ⟶ Sp R), τ ≫ x = P.β p → ∀ a, b' a p = ∑ c, ev τ (P.y p) (M a c) * b c p
def Ind (x : Sp R ⟶ Z) (b : Fin n → P.F) : Prop :=
  ∀ c : Fin n → R, (∀ (p : P.I) (τ : P.Y p ⟶ Sp R), τ ≫ x = P.β p → ∑ i, ev τ (P.y p) (c i) * b i p = 0) → c = 0
def Cmp (x : Sp R ⟶ Z) (b : Fin n → P.F) (b' : Fin m → P.F) : Prop :=
  Ind x b ∧ Ind x b' ∧ (∃ M, Rel x b' M b) ∧ ∃ M', Rel x b M' b'
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
theorem Rel.map {M} (h : Rel x b' M b) (φ : R →+* R') : Rel (spMap φ ≫ x) b' (M.map φ) b := fun p τ e a => by
  rw [h p (τ ≫ spMap φ) (by rw [Category.assoc, e]) a]
  simp only [ev_comp, Matrix.map_apply]
def TraitCmp (x : Sp R ⟶ Z) (b : Fin n → P.F) (b' : Fin m → P.F) : Prop :=
  ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ φ : R →+* W, Function.Injective φ →
    Cmp (spMap φ ≫ x) b b'
section Base
variable {Z : Scheme.{0}} {P : Probes Z} {n m : ℕ}
def GenPt (η : Z) : Prop := ∀ q : Z, q ⤳ η → q = η
variable [IsLocallyNoetherian Z] (hZ : Geo.Tor.IsNormalScheme Z) (z : Z ⟶ Sp ℤ) [Flat z]
include hZ
def GeoCmp (V : Z.Opens) (b : Fin n → P.F) (b' : Fin m → P.F) : Prop :=
  ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ χ : Sp W ⟶ Z, (∀ q, χ q ∈ V) →
    (∀ q, GenPt ((Out.jK W ≫ χ) q)) → Cmp χ b b'
include z
def Tr {Z₁ : Scheme.{0}} (A : LB Z₁) (f : Z ⟶ Z₁) (r s : ℤ) (θ : A.ι → Fin 1 → P.F) (v : A.ι → Fin n → P.F) : Prop :=
  ∀ (i j : A.ι) (K : Type) [Field K] (x : Sp K ⟶ Z) (pt : Sp K), f (x pt) ∈ A.U i → f (x pt) ∈ A.U j →
    ∃ (C : Matrix (Fin 1) (Fin 1) K) (M : Matrix (Fin n) (Fin n) K) (c d : ((Sp K).presheaf.stalk pt)ˣ),
      Rel x (θ i) C (θ j) ∧ Rel x (v i) M (v j) ∧
      ev (𝟙 _) pt C.det = c.val ∧ ev (𝟙 _) pt M.det = d.val ∧ gm (x ≫ f) pt _ (A.g i j) = c ^ r * d ^ s
end Base
section Values
open MonoidalCategory CartesianMonoidalCategory ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.LN TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
def cv {T : Scheme.{0}} {R : Type} [CommRing R] (x : Sp R ⟶ T) : Γ(T, ⊤) →+* R :=
  (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom
variable {Z Z₁ : Scheme.{0}}
structure Pt (G : Over Z) (L : LB G.left) where

  Y : Scheme.{0}

  g : Y ⟶ G.left

  y : Y

  k : L.ι

  hk : g y ∈ L.U k
abbrev probes (G : Over Z) (L : LB G.left) : Probes Z := ⟨Pt G L, Pt.Y, Pt.y, fun p => p.g ≫ G.hom⟩
def sg {G : Over Z} {L : LB G.left} {N : ℕ} {T : Over Z} (s : LB.Sec (LPow G L (N : ℤ) T)) {Y : Scheme.{0}}
    (r : Y ⟶ (T ⊗ G).left) (y : Y) (j : L.ι) : Y.presheaf.stalk y :=
  gs r y (LB.wchart L (fun _ : Fin 1 => (snd T G).left) (fun _ => j)) (s.f (fun _ => j))
def Comes {G : Over Z} {L : LB G.left} (N : ℕ) {W : Type} [CommRing W] (χ : Sp W ⟶ Z) (v : (probes G L).F) : Prop :=
  ∀ (Y' : Scheme.{0}) (ψ : Y' ⟶ G.left) (σ : Y' ⟶ Sp W), σ ≫ χ = ψ ≫ G.hom →
    ∃ a : LB.Sec (LB.LinComb L (fun _ : Fin 1 => ψ) (fun _ => (N : ℤ))), ∀ (p : Pt G L) (r : p.Y ⟶ Y'), r ≫ ψ = p.g →
      gs r p.y (LB.wchart L (fun _ : Fin 1 => ψ) (fun _ => p.k)) (a.f (fun _ => p.k)) = v p
def Bas {G : Over Z} {L : LB G.left} (N : ℕ) {W : Type} [CommRing W] (χ : Sp W ⟶ Z) {n : ℕ} (v : Fin n → (probes G L).F) :
    Prop :=
  Ind χ v ∧ (∀ i, Comes N χ (v i)) ∧ ∀ v', Comes N χ v' → ∃ c : Fin n → W, ∀ (p : Pt G L) (τ : p.Y ⟶ Sp W),
    τ ≫ χ = p.g ≫ G.hom → v' p = ∑ i, ev τ p.y (c i) * v i p
variable {G : Over Z} {G₁ : Over Z₁} {L : LB G.left} {L₁ : LB G₁.left} {f : Z ⟶ Z₁} {φ : G.left ⟶ G₁.left}
  (w : LB.Iso L (L₁.pull φ)) {N n : ℕ}
def IsVal {T : Over Z₁} (s : LB.Sec (LPow G₁ L₁ (N : ℤ) T)) (v : (probes G L).F) : Prop :=
  ∀ (p : Pt G L) (r : p.Y ⟶ (T ⊗ G₁).left) (j : L₁.ι), r ≫ (snd T G₁).left = p.g ≫ φ → φ (p.g p.y) ∈ L₁.U j →
    sg s r p.y j = (gw w p.g p.y j p.k ^ (N : ℤ)).val * v p
variable {w} (hφ : IsPullback φ G.hom G₁.hom f) (hw : PGen w) (hL : L.IsLB) (hL₁ : L₁.IsLB)
end Values
section Main
open MonoidalCategory CartesianMonoidalCategory MonObj NumberField
end Main
end GlobalTheory.FrameCmp


