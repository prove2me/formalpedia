-- Prove2me | solution 1 for GlobalTheory.FrameCmp.rel_of_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:36:52.177942+00:00
-- url     : https://prove2.me/submissions/a47f7ab4-29c8-4d5f-b184-c3931c5f0dcc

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
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_e1.hex_82.Thm_GlobalTheory_FrameCmp_ev_cv
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_98.hex_10.Thm_P2M_GlobalTheory_FrameCmp_whisker_snd__b1621618a75f
import Theorems.hex_78.hex_17.Thm_GlobalTheory_FrameCmp_lin_univ
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
open MonoidalCategory CartesianMonoidalCategory ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.LN TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
variable {Z Z₁ : Scheme.{0}}
variable {G : Over Z} {G₁ : Over Z₁} {L : LB G.left} {L₁ : LB G₁.left} {f : Z ⟶ Z₁} {φ : G.left ⟶ G₁.left}
  (w : LB.Iso L (L₁.pull φ)) {N n : ℕ}
variable {w} (hφ : IsPullback φ G.hom G₁.hom f) (hw : PGen w) (hL : L.IsLB) (hL₁ : L₁.IsLB)
include hφ hL₁
namespace GlobalTheory.FrameCmp
theorem _root_.solution {T₁ T₂ T' : Over Z₁} {h₁ : T' ⟶ T₁} {h₂ : T' ⟶ T₂} {m : ℕ}
    {b₁ : Fin m → LB.Sec (LPow G₁ L₁ (N : ℤ) T₁)} {b₂ : Fin n → LB.Sec (LPow G₁ L₁ (N : ℤ) T₂)}
    (M : Matrix (Fin m) (Fin n) Γ(T'.left, ⊤))
    (H : ∀ k, ∃ t, Lin G₁ L₁ N h₁ (fun _ : Fin 1 => b₁ k) (fun _ => 1) t ∧ Lin G₁ L₁ N h₂ b₂ (fun k' => M k k') t)
    {v₁ : Fin m → (probes G L).F} {v₂ : Fin n → (probes G L).F} (hv₁ : ∀ k, IsVal w (b₁ k) (v₁ k))
    (hv₂ : ∀ k, IsVal w (b₂ k) (v₂ k)) {R : Type} [CommRing R] (x : Sp R ⟶ Z) (x' : Sp R ⟶ T'.left)
    (hx : x' ≫ T'.hom = x ≫ f) : Rel x v₁ (M.map (cv x')) v₂ := by
  intro (p : Pt G L) (τ : p.Y ⟶ Sp R) (e : τ ≫ x = p.g ≫ G.hom) k
  obtain ⟨r, r₁, r₂⟩ := exists_lift G₁ T' (τ ≫ x') (p.g ≫ φ) (by
    rw [Category.assoc, hx, ← Category.assoc, e, Category.assoc, Category.assoc, hφ.w])
  obtain ⟨j, hj⟩ := exists_chart hL₁ (φ (p.g p.y))
  have hj' : (snd T' G₁).left (r p.y) ∈ L₁.U j := (congrArg (fun q => q p.y ∈ L₁.U j) r₂).mpr hj
  obtain ⟨t, t₁, t₂⟩ := H k
  have E := (lin_univ hL₁ t₁ r p.y j hj').symm.trans (lin_univ hL₁ t₂ r p.y j hj')
  rw [Fin.sum_univ_one, gs_eq _ _ ⊤ trivial, map_one, map_one, one_mul,
    hv₁ k p _ j (by rw [Category.assoc, whisker_snd', r₂]) hj] at E
  refine (Units.mul_right_inj (gw w p.g p.y j p.k ^ (N : ℤ))).1 (E.trans ((Finset.sum_congr rfl fun i _ => ?_).trans
    (Finset.mul_sum _ _ _).symm))
  rw [hv₂ i p _ j (by rw [Category.assoc, whisker_snd', r₂]) hj, r₁, ← ev_cv, mul_left_comm]
  rfl
end GlobalTheory.FrameCmp
