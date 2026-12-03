-- Prove2me | Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:01:19.027813+00:00
-- url     : https://prove2.me/theorems/a61f388b-a2fd-55f9-80a5-17c078ad02a1
-- title:
--   Card Nonempty
-- statement:
--   Definitions and structural lemmas for Card Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardNonempty.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d2.hex_6e.Thm_GlobalTheory_CatCoh_Desc_Glue_mono
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_CatCoh_Desc_Sep_mono
import Theorems.hex_4f.hex_f9.Thm_GlobalTheory_CatCoh_Desc_Van1_mono
import Theorems.hex_06.hex_67.Thm_GlobalTheory_CatCoh_Desc_Van2_mono
import Theorems.hex_db.hex_f9.Thm_GlobalTheory_CatCoh_Desc_VandermondeTwoBasis_CovBy_mono
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CechDR_IsPull1_smul
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_CechDR_IsPull2_smul
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.CechDR
namespace GlobalTheory.CechPoset
variable {κ : Type} [LinearOrder κ]
instance : SemilatticeSup {I : Finset κ // I.Nonempty} :=
  Subtype.semilatticeSup fun _ _ hx _ => hx.mono Finset.subset_union_left
abbrev NE (κ : Type) [LinearOrder κ] : Type := ({I : Finset κ // I.Nonempty})ᵒᵈ
abbrev ne (s : Finset κ) (h : s.Nonempty) : (NE κ)ᵒᵖ := op (OrderDual.toDual ⟨s, h⟩)
abbrev sub (a : (NE κ)ᵒᵖ) : Finset κ := (OrderDual.ofDual a.unop).1
theorem sub_nonempty (a : (NE κ)ᵒᵖ) : (sub a).Nonempty := (OrderDual.ofDual a.unop).2
theorem sub_subset {a b : (NE κ)ᵒᵖ} (f : a ⟶ b) : sub a ⊆ sub b := leOfHom f.unop
def homOf {a b : (NE κ)ᵒᵖ} (h : sub a ⊆ sub b) : a ⟶ b := (homOfLE (show b.unop ≤ a.unop from h)).op
def mn (a : (NE κ)ᵒᵖ) : κ := (sub a).min' (sub_nonempty a)
theorem mn_mem (a : (NE κ)ᵒᵖ) : mn a ∈ sub a := Finset.min'_mem _ _
theorem card_nonempty {p : ℕ} (s : {s : Finset κ // s.card = p + 1}) : s.1.Nonempty :=
  Finset.card_pos.1 (by rw [s.2]; omega)
theorem card_three {x y z : κ} (h₁ : x < y) (h₂ : y < z) : ({x, y, z} : Finset κ).card = 2 + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [h₁.ne, (h₁.trans h₂).ne]), Finset.card_pair h₂.ne]
section Cech
variable {R : Type} [CommRing R] (F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R)
abbrev CC (p : ℕ) : Type := ∀ s : {s : Finset κ // s.card = p + 1}, F.obj (ne s.1 (card_nonempty s))
def δ (p : ℕ) : CC F p →ₗ[R] CC F (p + 1) :=
  LinearMap.pi fun t => ∑ i : t.1, GlobalTheory.cubeSign t.1 i.1 •
    ((mp F (homOf (a := ne _ (card_nonempty (GlobalTheory.Cube.eraseIdx t i))) (b := ne _ (card_nonempty t))
      (Finset.erase_subset i.1 t.1))).toLinearMap ∘ₗ LinearMap.proj (GlobalTheory.Cube.eraseIdx t i))
def e0 : CC F 0 →ₗ[R] C0 F :=
  LinearMap.pi fun a => (mp F (homOf (a := ne {mn a} (Finset.singleton_nonempty _)) (b := a)
    (Finset.singleton_subset_iff.2 (mn_mem a)))).toLinearMap ∘ₗ
      LinearMap.proj (⟨{mn a}, Finset.card_singleton _⟩ : {s : Finset κ // s.card = 0 + 1})
theorem pair_subset {a b : (NE κ)ᵒᵖ} (f : a ⟶ b) : ({mn b, mn a} : Finset κ) ⊆ sub b := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mn_mem b
  · exact sub_subset f (mn_mem a)
theorem triple_subset {a b d : (NE κ)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ d) :
    ({mn d, mn b, mn a} : Finset κ) ⊆ sub d := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mn_mem d
  · exact sub_subset g (mn_mem b)
  · exact sub_subset g (sub_subset f (mn_mem a))
def e1 : CC F 1 →ₗ[R] C1 F :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun f =>
    if h : mn b < mn a then
      -((mp F (homOf (a := ne {mn b, mn a} (Finset.insert_nonempty _ _)) (b := b) (pair_subset f))).toLinearMap ∘ₗ
        LinearMap.proj (⟨{mn b, mn a}, Finset.card_pair h.ne⟩ : {s : Finset κ // s.card = 1 + 1}))
    else 0
def e2 : CC F 2 →ₗ[R] C2 F :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun d => LinearMap.pi fun f =>
    LinearMap.pi fun g =>
    if h : mn d < mn b ∧ mn b < mn a then
      -((mp F (homOf (a := ne {mn d, mn b, mn a} (Finset.insert_nonempty _ _)) (b := d)
          (triple_subset f g))).toLinearMap ∘ₗ
        LinearMap.proj (⟨{mn d, mn b, mn a}, card_three h.1 h.2⟩ : {s : Finset κ // s.card = 2 + 1}))
    else 0
end Cech
section Scheme
variable {R : Type} [CommRing R] {X : Scheme.{0}}
def cov (D : κ → X.Opens) (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) (I : NE κ) :
    X.affineOpens :=
  ⟨⨅ i ∈ (OrderDual.ofDual I).1, D i, hD _ (OrderDual.ofDual I).2⟩
theorem cov_mono (D : κ → X.Opens) (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) :
    Monotone (cov D hD) := fun _ _ h => show (⨅ i ∈ _, D i) ≤ ⨅ i ∈ _, D i from biInf_mono fun _ hi => h hi
abbrev covF (s : X ⟶ Sp R) (D : κ → X.Opens)
    (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R :=
  (cov_mono D hD).functor.op ⋙ OAff s
def res0 (s : X ⟶ Sp R) (D : κ → X.Opens)
    (hD : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) :
    LinearMap.ker (d0 (OAff s)) →ₗ[R] LinearMap.ker (d0 (covF s D hD)) where
  toFun g := ⟨fun I => g.1 (op (cov D hD I.unop)), by
    funext I J f
    exact congrFun (congrFun (congrFun (LinearMap.mem_ker.1 g.2) _) _) ((cov_mono D hD).functor.map f.unop).op⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem triv_pull_U {X' : Scheme.{0}} (φ : X' ⟶ X) (j : ((LB.triv X).pull φ).ι) :
    ((LB.triv X).pull φ).U j = ⊤ := by
  ext x; simp [LB.pull, LB.LinComb, LB.wchart]
def i0 {X' : Scheme.{0}} (φ : X' ⟶ X) : ((LB.triv X).pull φ).ι := fun _ => PUnit.unit
def trivCoord {X' : Scheme.{0}} {R' : Type} [CommRing R'] (φ : X' ⟶ X) (s' : X' ⟶ Sp R') (V : X'.Opens) :
    GlobalTheory.AbLaw.SecOnR s' ((LB.triv X).pull φ) V →ₗ[R'] Sec s' V where
  toFun x := Sec.res s' (le_inf le_rfl (by rw [triv_pull_U]; exact le_top)) (GlobalTheory.AbLaw.SecOnR.coord x (i0 φ))
  map_add' x y := by simp [GlobalTheory.AbLaw.SecOnR.coord_add]; exact map_add _ _ _
  map_smul' r x := by
    have e : (show Sec s' _ from (r • x).coord (i0 φ)) = r • (show Sec s' _ from x.coord (i0 φ)) := by
      rw [GlobalTheory.AbLaw.SecOnR.coord_base_smul]; rfl
    exact (congrArg (Sec.res s' _) e).trans (map_smul _ _ _)
def Φ {R' : Type} [CommRing R'] [Algebra R R'] {X' : Scheme.{0}} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'}
    {φ : X' ⟶ X} (w : φ ≫ s = s' ≫ spMap (algebraMap R R')) (D : κ → X.Opens)
    (hD' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, φ ⁻¹ᵁ D i)) (p : ℕ) :
    R' ⊗[R] (GlobalTheory.AbLaw.cechLB s (LB.triv X) D).X p →ₗ[R'] CC (covF s' (fun i => φ ⁻¹ᵁ D i) hD') p :=
  (LinearMap.pi fun t => trivCoord φ s' (⨅ i ∈ t.1, φ ⁻¹ᵁ D i) ∘ₗ LinearMap.proj t) ∘ₗ
    GlobalTheory.AbLaw.secTermBaseChange (LB.triv X) D w (p + 1)
def one (s : X ⟶ Sp R) (D : κ → X.Opens) : (GlobalTheory.AbLaw.cechLB s (LB.triv X) D).X 0 :=
  fun t => GlobalTheory.AbLaw.SecOnR.of s _ _ ((GlobalTheory.AbLaw.secOnTrivEquiv _).symm 1)
def pr {X' X'' : Scheme.{0}} {ψ : X'' ⟶ X'} (D' : κ → X'.Opens)
    (hD' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D' i)) (D'' : κ → X''.Opens)
    (hD'' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D'' i)) (hle : ∀ i, D'' i ≤ ψ ⁻¹ᵁ D' i)
    (I : NE κ) : Pair ψ :=
  ⟨(cov D'' hD'' I, cov D' hD' I), show (⨅ i ∈ _, D'' i) ≤ ψ ⁻¹ᵁ (⨅ i ∈ _, D' i) by
    rw [GlobalTheory.AbLaw.preimage_biInf]; exact iInf₂_mono fun i _ => hle i⟩
def pullCoef {R' R'' : Type} [CommRing R'] [CommRing R''] {X' X'' : Scheme.{0}} {s' : X' ⟶ Sp R'}
    {s'' : X'' ⟶ Sp R''} {σ : R' →+* R''} {ψ : X'' ⟶ X'} (w : ψ ≫ s' = s'' ≫ spMap σ) (D' : κ → X'.Opens)
    (hD' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D' i)) (D'' : κ → X''.Opens)
    (hD'' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D'' i)) (hle : ∀ i, D'' i ≤ ψ ⁻¹ᵁ D' i) :
    CoefMap σ (covF s' D' hD') (covF s'' D'' hD'') where
  G := 𝟭 _
  α I := (pairPull w).α (op (pr D' hD' D'' hD'' hle I.unop))
  naturality {I J} f b := by
    have := (pairPull w).naturality (homOfLE (show pr D' hD' D'' hD'' hle J.unop ≤ pr D' hD' D'' hD'' hle I.unop from
      Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨(cov_mono D'' hD'') (leOfHom f.unop), (cov_mono D' hD') (leOfHom f.unop)⟩))).op b
    exact this
  smul I r b := (pairPull w).smul (op (pr D' hD' D'' hD'' hle I.unop)) r b
end Scheme
end GlobalTheory.CechPoset


