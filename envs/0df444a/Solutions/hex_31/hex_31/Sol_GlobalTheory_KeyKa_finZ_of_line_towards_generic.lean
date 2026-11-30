-- Prove2me | solution 1 for GlobalTheory.KeyKa.finZ_of_line_towards_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:31.248903+00:00
-- url     : https://prove2.me/submissions/db733214-bc56-472b-bde6-389143987d2d

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Theorems.hex_40.hex_93.Thm_GlobalTheory_LineFinite_exists_two_fibres
import Theorems.hex_0c.hex_61.Thm_GlobalTheory_LineFinite_isIrreducible_preimage
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_LineFinite_mem_nonzeroLocus_iff
import Theorems.hex_f0.hex_e3.Thm_GlobalTheory_LineFinite_linearMap_comp_eq_on_smul_of_eq
import Theorems.hex_a5.hex_39.Thm_GlobalTheory_LineFinite_valT_coords
import Theorems.hex_f2.hex_0e.Thm_GlobalTheory_LineFinite_exists_chart_pt
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_LineFinite_exists_pt
import Theorems.hex_52.hex_25.Thm_GlobalTheory_LineFinite_relation
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_68.hex_de.Thm_GlobalTheory_DimCut_isClosed_singleton_of_finite
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_40.hex_07.Thm_GlobalTheory_KeyKa_EtBaseChange_mem_nonzeroLocus_via
import Theorems.hex_d8.hex_28.Thm_GlobalTheory_KeyKa_sections_separate_points_and_tangents
import Theorems.hex_31.hex_06.Thm_GlobalTheory_KeyKa_topologicalKrullDim_le_of_finite_zeros
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4a.hex_ef.Thm_GlobalTheory_SqZero_exists_chart_pt
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory.LineFinite
namespace GlobalTheory.KeyKa
theorem _root_.solution : Out.Laws → ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K] (x : KeyIn k) (x' : KeyIn K) φ w (n : ℕ) (b : Fin (n ^ x.P.g) → RR x n) (b' : Fin (n ^ x.P.g) → RR x' n) (r : ℕ) (s : Fin r → RR x n) (s' : Fin r → RR x' n) (i₀ : Fin r) (s₀ s₁ : RR x' n) (T : Fin (n ^ x.P.g) → K) (t : K), 4 ≤ n → KeyVia x' x (algebraMap k K) φ w → IsBasis x b → (∀ j, SecVia x' x φ w (b' j) (b j)) → FinZ x s → AlgebraicIndependent k T → (∀ i, i ≠ i₀ → SecVia x' x φ w (s' i) (s i)) → SecVia x' x φ w s₀ (s i₀) → Coords x' b' T s₁.f → (∀ c, (show Γ(x'.P.A.left, x'.P.L.U c) from (s' i₀).f c) = AbLaw.cst x'.P.A.hom _ (1 - t) * (show Γ(x'.P.A.left, x'.P.L.U c) from s₀.f c) + AbLaw.cst x'.P.A.hom _ t * (show Γ(x'.P.A.left, x'.P.L.U c) from s₁.f c)) → FinZ x' s' := by
  intro hL k K _ _ _ _ _ x x' φ w n b b' r s s' i₀ s₀ s₁ T t hn ⟨_, _, _, hp, _⟩ hb hb' hs hT hs' hs₀ hs₁ hσ
  have := x.P.isAb.proper
  have := x'.P.isAb.proper
  have := LocallyOfFiniteType.jacobsonSpace x.P.A.hom
  have := LocallyOfFiniteType.isLocallyNoetherian x'.P.A.hom
  have : CompactSpace x'.P.A.left := QuasiCompact.compactSpace_of_compactSpace x'.P.A.hom
  have : IsNoetherian x'.P.A.left := {}
  have cl : ∀ {Y : Scheme.{0}} {J : Type} (P : J → Prop) (D : J → Y.Opens), IsClosed {y : Y | ∀ i, P i → y ∉ D i} :=
    fun P D => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => (D i).isOpen.isClosed_compl
  have hfib : ∀ y : x.P.A.left, IsClosed ({y} : Set x.P.A.left) → (φ ⁻¹' {y}).Subsingleton := fun y hy a ha a' ha' => by
    obtain ⟨z, z', -, -, h⟩ := exists_pt hp.1 y hy
    obtain ⟨q, rfl⟩ := h a ha
    obtain ⟨q', rfl⟩ := h a' ha'
    exact congrArg z'.left (Subsingleton.elim (α := PrimeSpectrum K) q q')
  let X : Set x.P.A.left := {y | ∀ i, i ≠ i₀ → y ∉ Out.nonzeroLocus (s i)}
  let Z : Set x.P.A.left := {y | ∀ i, y ∉ Out.nonzeroLocus (s i)}
  let Z' : Set x'.P.A.left := {y | ∀ i, y ∉ Out.nonzeroLocus (s' i)}
  have hX : IsClosed X := cl _ _
  have hZ : IsClosed Z := by simpa using cl (fun _ => True) fun i => Out.nonzeroLocus (s i)
  have hZ' : IsClosed Z' := by simpa using cl (fun _ => True) fun i => Out.nonzeroLocus (s' i)
  have hle : Z' ⊆ φ ⁻¹' X := fun y hy i hi h => hy i (EtBaseChange.mem_nonzeroLocus_via (hs' i hi) y h)
  by_contra hi
  have hi' : Z'.Infinite := hi
  have hfin : (φ ⁻¹' Z).Finite := Set.Finite.preimage' hs fun y hy =>
    (hfib y (GlobalTheory.DimCut.isClosed_singleton_of_finite hZ hs hy)).finite
  have hd : topologicalKrullDim (φ ⁻¹' X) ≤ 1 := by
    have := GlobalTheory.KeyKa.topologicalKrullDim_le_of_finite_zeros hL K x' n 1 (fun _ => s₀) (φ ⁻¹' X) (by omega)
      (hX.preimage φ.continuous) (hi'.nonempty.mono hle) (hfin.subset fun y hy i h => by
        by_cases e : i = i₀
        · subst e
          exact hy.2 0 (EtBaseChange.mem_nonzeroLocus_via hs₀ y h)
        · exact hy.1 i e h)
    exact_mod_cast this
  obtain ⟨y₁, y₂, hne, c₁, c₂, hX₁, hZ₁, l₁, l₂⟩ := exists_two_fibres φ.continuous (isIrreducible_preimage hp.1) hfib
    hX (Z := Z) hs hd hZ' hle hi'
  obtain ⟨z₁, z₁', p₁, e₁, -⟩ := exists_pt hp.1 y₁ c₁
  obtain ⟨z₂, z₂', p₂, e₂, -⟩ := exists_pt hp.1 y₂ c₂
  obtain ⟨d₁, h₁⟩ := exists_chart_pt x z₁
  obtain ⟨d₂, h₂⟩ := exists_chart_pt x z₂
  let q : Sp K := IsLocalRing.closedPoint K
  let q₀ : Sp k := IsLocalRing.closedPoint k
  have r₁ := relation hb' hs₀ hs₁ hσ z₁ z₁' e₁ d₁ h₁ q
    (l₁ (show φ (z₁'.left q) = y₁ from (congrArg (fun m => m q) e₁).trans (p₁ _)) i₀)
  have r₂ := relation hb' hs₀ hs₁ hσ z₂ z₂' e₂ d₂ h₂ q
    (l₂ (show φ (z₂'.left q) = y₂ from (congrArg (fun m => m q) e₂).trans (p₂ _)) i₀)
  have ha : valT (T := k) z₁.left (x.P.L.U d₁) ((s i₀).f d₁) ≠ 0 := by
    refine (mem_nonzeroLocus_iff (s i₀) z₁.left d₁ h₁ q₀).1 ?_
    by_contra h
    refine hZ₁ fun i => ?_
    by_cases e : i = i₀
    · rw [e, ← p₁ q₀]
      exact h
    · exact hX₁ i e
  obtain ⟨σ, hσ₁, hσ₂⟩ := (GlobalTheory.KeyKa.sections_separate_points_and_tangents hL k x n hn).2 z₁ z₂ d₁ d₂
    (fun e => hne ((p₁ q₀).symm.trans (e ▸ p₂ q₀))) h₁ h₂
  obtain ⟨c, hc, -⟩ := hb σ
  exact hσ₂ ((valT_coords hc z₂ d₂ h₂).trans (linearMap_comp_eq_on_smul_of_eq hT.linearIndependent t _ _ _ _ c ha r₁ r₂
    ((valT_coords hc z₁ d₁ h₁).symm.trans hσ₁)))
end GlobalTheory.KeyKa
