-- Prove2me | solution 1 for GlobalTheory.PureType.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:54:29.981228+00:00
-- url     : https://prove2.me/submissions/33fd04ad-05d3-41a7-8298-5c3cd215b35c

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_PureType_lat_eq_top
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_PureType_exists_tangent_over
import Theorems.hex_ce.hex_c1.Thm_GlobalTheory_PureType_exists_isThetaUnif
import Theorems.hex_14.hex_4c.Thm_GlobalTheory_PureType_exists_baseChange
import Theorems.hex_5c.hex_37.Thm_GlobalTheory_PureType_finiteDimensional_base
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureType
theorem _root_.solution (h₁ : N1ab) (h₂ : N1c) (hT : ThetaUnifAV) (hB : Out.PolBaseChangeSt)
    (hper : ∀ D : Datum H, (∃ (g : ℕ) (ty : Fin g → (E →+* ℂ)), IsTypeFn H D.p D.q ty) ∧
      ∀ (g : ℕ) (ty : Fin g → (E →+* ℂ)), IsTypeFn H D.p D.q ty → ∃ Pe, IsPeriod D ty Pe)
    (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (P : Out.PolAV (Sp (𝓞 M))) (hg : P.g = 1)
    (v : epsR (𝓞 M) ⟶ P.A) (hv : IsTangent v)
    (hcm : ∀ (PC : Out.PolAV (Sp ℂ)) (ψ : PC.A.left ⟶ P.A.left) (u : HolUnif PC.A PC.L PC.g), PC.g = 1 →
      IsGrpPullback PC.A P.A (spMap ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))) ψ → LBIso PC.L (P.L.pull ψ) →
      IsThetaUnif u → ∃ c, IsQuadLattice u.Λ H.d c)
    (D : Datum H) (hD : 1 ≤ D.p + D.q) (l : Level H) :
    ∃ (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
      (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (k : IntermediateField ℚ ℂ)
      (P₀ : Out.PolAV (Sp k)) (v₀ : epsR k ⟶ P₀.A) (PC : Out.PolAV (Sp ℂ)) (ψ : PC.A.left ⟶ P₀.A.left)
      (u₀ : HolUnif PC.A PC.L PC.g) (c : ℂ),
      KA l ≤ k ∧ FiniteDimensional ℚ k ∧ P₀.g = 1 ∧ IsTangent v₀ ∧ PC.g = 1 ∧
      IsGrpPullback PC.A P₀.A (spMap (algebraMap k ℂ)) ψ ∧ LBIso PC.L (P₀.L.pull ψ) ∧ IsThetaUnif u₀ ∧ c ≠ 0 ∧
      IsQuadLattice u₀.Λ H.d c ∧
      (∃ (f : 𝓞 M →+* k) (π : P₀.A.left ⟶ P.A.left), IsGrpPullback P₀.A P.A (spMap f) π ∧
        v₀.left ≫ π = spMap (Chart.dualMapR f) ≫ v.left) ∧
      (D.q = 0 → lat hP H.rt0 = ⊤ ∧ Nontrivial (FU.Di i).La) := by
  obtain ⟨Xo⟩ := h₁ E H D l hD
  obtain ⟨g, ty, hty⟩ := (hper D).1
  obtain ⟨FU⟩ := h₂ E H D l Xo (algebraMap (KA l) ℂ) g ty hD rfl hty
  let i : Fin FU.n := ⟨0, FU.n_pos⟩
  obtain ⟨Pe, hP⟩ := (hper (FU.Di i)).2 g ty (by rw [(FU.sig i).1, (FU.sig i).2]; exact hty)
  have := finiteDimensional_base l
  let k : IntermediateField ℚ ℂ := M ⊔ KA l
  let f : 𝓞 M →+* k := (IntermediateField.inclusion (le_sup_left : M ≤ k)).toRingHom.comp (algebraMap (𝓞 M) M)
  obtain ⟨P₀, π, hg₀, hπ, hL₀⟩ := exists_baseChange hB (spMap f) P
  obtain ⟨PC, ψ, hgC, hψ, hLC⟩ := exists_baseChange hB (spMap (algebraMap k ℂ)) P₀
  obtain ⟨v₀, hv₀, hv₁⟩ := exists_tangent_over f hπ hv
  obtain ⟨u₀, hu⟩ := exists_isThetaUnif hT PC
  have hC : PC.g = 1 := hgC.trans (hg₀.trans hg)
  have hL : LBIso PC.L (P.L.pull (ψ ≫ π)) :=
    LBIso.trans PC.isLB (pull_isLB P₀.isLB ψ) (pull_isLB P.isLB _) hLC
      (LBIso.chartPull (chartPullPull P₀.L ψ ψ rfl) (chartPullSame P.L _ _ _ ψ fun _ => rfl) hL₀)
  obtain ⟨c, hc⟩ := hcm PC (ψ ≫ π) u₀ hC ((hψ.comp hπ).congr (by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; rfl) rfl) hL hu
  refine ⟨Xo, g, ty, FU, i, Pe, hP, k, P₀, v₀, PC, ψ, u₀, c, le_sup_right, inferInstance, hg₀.trans hg, hv₀, hC, hψ,
    hLC, hu, ?_, hc, ⟨f, π, hπ, hv₁⟩, fun hq => ⟨lat_eq_top hP (hq ▸ hty), ?_⟩⟩
  · rintro rfl
    have h0 : Submodule.span ℝ (u₀.Λ : Set (Fin PC.g → ℂ)) ≤ ⊥ := Submodule.span_le.2 fun z hz => by
      obtain ⟨m, n, rfl⟩ := (hc z).1 hz
      funext _; simp
    rw [u₀.full] at h0
    have e : (fun _ => 1 : Fin PC.g → ℂ) = 0 := h0 Submodule.mem_top
    exact one_ne_zero (congrFun e ⟨0, by omega⟩)
  · refine Module.nontrivial_of_finrank_pos (R := 𝓞 E) ?_
    rw [(FU.Di i).rank, (FU.sig i).1, (FU.sig i).2]; omega
end GlobalTheory.PureType
