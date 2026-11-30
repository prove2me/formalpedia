-- Prove2me | Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:29:56.215915+00:00
-- url     : https://prove2.me/theorems/b87ac436-98d2-5bfe-b23c-715ed65aacfd
-- title:
--   Exists Split Torus Kernel Generic Fibre
-- statement:
--   Definitions and structural lemmas for Exists Split Torus Kernel Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSplitTorusKernelGenericFibre.lean

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_LocTriv_appLE_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ec.hex_09.Thm_GlobalTheory_ZJ_SplitPull_appLE_app
import Theorems.hex_cc.hex_af.Thm_GlobalTheory_splitTorus_baseChange
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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


set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
namespace GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
section
variable {S : Scheme.{0}} {H : Over S} [GrpObj H] (C : Charts H.left) {d : ℕ} (a : {i // C.wt i = C.c₀})
  (j : Fin d → C.I)
def Rel {Y : Over S} (k : Y ⟶ H) (s : Y ⟶ splitTorus S (Fin d → ℤ)) : Prop :=
  ∀ (n : Fin d) (h : ⊤ ≤ k.left ⁻¹ᵁ C.W a) (h₁ : ⊤ ≤ (1 : Y ⟶ H).left ⁻¹ᵁ C.W a),
    (k.left.appLE _ ⊤ h).hom (C.r a (j n)) =
      s.left.appTop.hom (charUnit S (Fin d → ℤ) (Pi.single n 1)).val *
        ((1 : Y ⟶ H).left.appLE _ ⊤ h₁).hom (C.r a (j n))
def GraphRep {K₀ K₁ : Over S} (κ : K₀ ⟶ H) (p : K₁ ⟶ K₀) (u : K₁ ⟶ splitTorus S (Fin d → ℤ)) : Prop :=
  Mono κ ∧ (∀ (Y : Over S) (k : Y ⟶ H), C.InK a k ↔ ∃ l, k = l ≫ κ) ∧
    (∀ (Y : Over S) (m m' : Y ⟶ K₁), m ≫ p = m' ≫ p → m ≫ u = m' ≫ u → m = m') ∧
    ∀ (Y : Over S) (l : Y ⟶ K₀) (s : Y ⟶ splitTorus S (Fin d → ℤ)),
      Rel C a j (l ≫ κ) s ↔ ∃ m, m ≫ p = l ∧ m ≫ u = s
theorem one_left_eq (Y : Over S) : (1 : Y ⟶ H).left = Y.hom ≫ eSec H := by
  rw [Hom.one_def, Over.comp_left]
  rfl
variable {C a j}
variable {K₀ K₁ : Over S} {κ : K₀ ⟶ H} {p : K₁ ⟶ K₀} {u : K₁ ⟶ splitTorus S (Fin d → ℤ)}
end
section
variable {S S' : Scheme.{0}} (t : S' ⟶ S)
theorem homEquiv_left {Y : Over S'} {A : Over S} (k : (Over.map t).obj Y ⟶ A) :
    ((Over.mapPullbackAdj t).homEquiv Y A k).left ≫ pullback.fst A.hom t = k.left := by
  rw [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact pullback.lift_fst _ _ _
variable {G : Over S} [GrpObj G] [IsAffineHom (pullback.fst G.hom t)] {C : Charts G.left} {d : ℕ}
  {a : {i // C.wt i = C.c₀}} {j : Fin d → C.I}
omit [IsAffineHom (pullback.fst G.hom t)] in
theorem eSec_fst : eSec ((Over.pullback t).obj G) ≫ pullback.fst G.hom t = t ≫ eSec G := by
  rw [eSec, eSec, Functor.obj.η_def, Over.comp_left, Over.ε_pullback_left, Category.assoc, IsIso.inv_comp_eq,
    ← pullback.condition_assoc]
  exact (pullback.lift_fst _ _ _).trans (by simp)
omit [IsAffineHom (pullback.fst G.hom t)] in
theorem one_fst (Y : Over S') : (1 : (Over.map t).obj Y ⟶ G).left =
    (1 : Y ⟶ (Over.pullback t).obj G).left ≫ pullback.fst G.hom t := by
  rw [one_left_eq, one_left_eq]
  exact ((Category.assoc _ _ _).trans ((congrArg (Y.hom ≫ ·) (eSec_fst t)).trans (Category.assoc _ _ _).symm)).symm
omit [GrpObj G] [IsAffineHom (pullback.fst G.hom t)] in
theorem le_iff_of_eq {Y : Scheme.{0}} (r : Y ⟶ pullback G.hom t) (s : Y ⟶ G.left) (hs : s = r ≫ pullback.fst G.hom t)
    (V : G.left.Opens) : ⊤ ≤ r ⁻¹ᵁ pullback.fst G.hom t ⁻¹ᵁ V ↔ ⊤ ≤ s ⁻¹ᵁ V := by
  subst hs
  rfl
theorem inK_pull {Y : Over S'} (k : (Over.map t).obj Y ⟶ G) :
    Charts.InK (H := (Over.pullback t).obj G) (C.pull (pullback.fst G.hom t)) a
      ((Over.mapPullbackAdj t).homEquiv Y G k) ↔ C.InK a k := by
  have e := (homEquiv_left t k).symm
  have e₁ := one_fst t (G := G) Y
  constructor
  · rintro ⟨h, h₁, hh⟩
    refine ⟨(le_iff_of_eq t _ _ e _).1 h, (le_iff_of_eq t _ _ e₁ _).1 h₁, fun i hi => ?_⟩
    exact (appLE_app _ _ _ e _ h _ _).symm.trans ((hh i hi).trans (appLE_app _ _ _ e₁ _ h₁ _ _))
  · rintro ⟨h, h₁, hh⟩
    refine ⟨(le_iff_of_eq t _ _ e _).2 h, (le_iff_of_eq t _ _ e₁ _).2 h₁, fun i hi => ?_⟩
    exact (appLE_app _ _ _ e _ _ h _).trans ((hh i hi).trans (appLE_app _ _ _ e₁ _ _ h₁ _).symm)
theorem rel_pull {Y : Over S'} (k : (Over.map t).obj Y ⟶ G) (s : (Over.map t).obj Y ⟶ splitTorus S (Fin d → ℤ))
    (s' : Y ⟶ splitTorus S' (Fin d → ℤ))
    (hs : ∀ χ, s'.left.appTop.hom (charUnit S' (Fin d → ℤ) χ).val = s.left.appTop.hom (charUnit S (Fin d → ℤ) χ).val) :
    Rel (H := (Over.pullback t).obj G) (C.pull (pullback.fst G.hom t)) a j
      ((Over.mapPullbackAdj t).homEquiv Y G k) s' ↔ Rel C a j k s := by
  have e := (homEquiv_left t k).symm
  have e₁ := one_fst t (G := G) Y
  constructor
  · intro hh n h h₁
    have := hh n ((le_iff_of_eq t _ _ e _).2 h) ((le_iff_of_eq t _ _ e₁ _).2 h₁)
    rw [hs] at this
    exact (appLE_app _ _ _ e _ _ h _).symm.trans (this.trans
      (congrArg₂ (fun x y : Γ(Y.left, ⊤) => x * y) rfl (appLE_app _ _ _ e₁ _ _ h₁ _)))
  · intro hh n h h₁
    have := hh n ((le_iff_of_eq t _ _ e _).1 h) ((le_iff_of_eq t _ _ e₁ _).1 h₁)
    rw [hs]
    exact (appLE_app _ _ _ e _ h _ _).trans (this.trans (congrArg (_ * ·) (appLE_app _ _ _ e₁ _ h₁ _ _).symm))
theorem GraphRep.pull {K₀ K₁ : Over S} {κ : K₀ ⟶ G} {p : K₁ ⟶ K₀} {u : K₁ ⟶ splitTorus S (Fin d → ℤ)}
    (hr : GraphRep C a j κ p u) :
    ∃ e : splitTorus S' (Fin d → ℤ) ≅ (Over.pullback t).obj (splitTorus S (Fin d → ℤ)),
      GraphRep (H := (Over.pullback t).obj G) (C.pull (pullback.fst G.hom t)) a j ((Over.pullback t).map κ)
        ((Over.pullback t).map p) ((Over.pullback t).map u ≫ e.inv) := by
  obtain ⟨e, -, he⟩ := splitTorus_baseChange S S' t (Fin d → ℤ)
  obtain ⟨mκ, hκ, hj, hp⟩ := hr
  let adj := Over.mapPullbackAdj t
  have nat : ∀ {Y : Over S'} {A B : Over S} (f : (Over.map t).obj Y ⟶ A) (g : A ⟶ B),
      adj.homEquiv Y A f ≫ (Over.pullback t).map g = adj.homEquiv Y B (f ≫ g) :=
    fun f g => (adj.homEquiv_naturality_right f g).symm
  refine ⟨e, inferInstance, fun Y k => ?_, fun Y m m' h h' => ?_, fun Y l s' => ?_⟩
  · obtain ⟨k, rfl⟩ := (adj.homEquiv Y G).surjective k
    refine (inK_pull t k).trans ((hκ _ k).trans ⟨?_, ?_⟩)
    · rintro ⟨l, rfl⟩
      exact ⟨_, (nat l κ).symm⟩
    · rintro ⟨l, hl⟩
      obtain ⟨l, rfl⟩ := (adj.homEquiv Y K₀).surjective l
      exact ⟨l, (adj.homEquiv Y G).injective (hl.trans (nat l κ))⟩
  · obtain ⟨m, rfl⟩ := (adj.homEquiv Y K₁).surjective m
    obtain ⟨m', rfl⟩ := (adj.homEquiv Y K₁).surjective m'
    rw [← Category.assoc, ← Category.assoc, cancel_mono, nat, nat] at h'
    rw [nat, nat] at h
    rw [hj _ m m' ((adj.homEquiv _ _).injective h) ((adj.homEquiv _ _).injective h')]
  · obtain ⟨l, rfl⟩ := (adj.homEquiv Y K₀).surjective l
    obtain ⟨s, hs⟩ := (adj.homEquiv Y (splitTorus S (Fin d → ℤ))).surjective (s' ≫ e.hom)
    rw [nat]
    refine (rel_pull t (l ≫ κ) s s' fun χ => ?_).trans ((hp _ l s).trans ⟨?_, ?_⟩)
    · have h1 : s.left = s'.left ≫ e.hom.left ≫ pullback.fst (splitTorus S (Fin d → ℤ)).hom t := by
        rw [← homEquiv_left t s, hs, Over.comp_left, Category.assoc]
      rw [h1, ← he χ, Scheme.Hom.comp_appTop s'.left]
      rfl
    · rintro ⟨m, rfl, rfl⟩
      refine ⟨adj.homEquiv _ _ m, nat _ _, ?_⟩
      rw [← Category.assoc, nat, hs, Category.assoc, e.hom_inv_id, Category.comp_id]
    · rintro ⟨m, h, h'⟩
      obtain ⟨m, rfl⟩ := (adj.homEquiv Y K₁).surjective m
      rw [← Category.assoc, Iso.comp_inv_eq, ← hs, nat] at h'
      rw [nat] at h
      exact ⟨m, (adj.homEquiv _ _).injective h, (adj.homEquiv _ _).injective h'⟩
end
end GlobalTheory.ZJ.GenericTorus


