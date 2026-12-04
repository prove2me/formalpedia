-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.mem_Zg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:50:31.248825+00:00
-- url     : https://prove2.me/submissions/928e2ba1-5d24-4550-9b4d-a7c31469734f

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_RealIndexBound_chi_eq_one
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
  {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj ((R.toCx F).data F.cr false) P c}
  {w : ∀ j, (Fin (O.nZ j) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL)} {inc : P →* G}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution (h1 : R.grp_levels F) (h2 : R.grp_chiW) (hinc : F.P0 ≤ inc.range) (j : Fin D.R.m)
    (hρ : ∀ g x, w j (O.ρ j g x) = (R.FW j).ρ (inc g) (w j x)) (hU : O.U = F.P0.comap inc)
    (hψ : ∀ (g : P) (hg : inc g ∈ F.P0), ((O.ψ g : 𝓞 D.what₂.LL) : D.what₂.LL) = (F.ψ0⁻¹ ⟨inc g, hg⟩ : D.what₂.LLˣ))
    (he : ∀ x, w j (O.e j x) = goodOp R j (w j x)) (hV : O.V₀ j = LinearMap.range (O.e j))
    (x : Fin (O.nZ j) → D.what₂.LL) : x ∈ O.Zg j ↔ w j x ∈ R.WL F false j := by
  have e1 : x ∈ eig (O.ρ j) O.U O.ψ ↔ ∀ u : O.U, O.ρ j u x = ((O.ψ u : 𝓞 D.what₂.LL) : D.what₂.LL) • x := by
    unfold eig
    rw [Submodule.mem_iInf]
    exact forall_congr' fun u => sub_eq_zero
  have e2 : ∀ (g : P) (hg : inc g ∈ F.P0), O.ρ j g x = ((O.ψ g : 𝓞 D.what₂.LL) : D.what₂.LL) • x ↔
      (R.FW j).ρ (inc g) (w j x) = (((R.FW j).chi (inc g) * F.ψ0⁻¹ ⟨inc g, hg⟩ : D.what₂.LLˣ) : D.what₂.LL) • w j x :=
    fun g hg => by
      rw [chi_eq_one h1 h2 j hg, one_mul, ← hψ g hg, ← hρ, ← LinearEquiv.map_smul, (w j).injective.eq_iff]
  refine and_congr (e1.trans ⟨?_, fun h u => ?_⟩) ⟨?_, ?_⟩
  · rintro h ⟨g, hg⟩
    obtain ⟨p, rfl⟩ := hinc hg
    exact (e2 p hg).1 (h ⟨p, hU ▸ hg⟩)
  · have hg : inc u ∈ F.P0 := (hU ▸ u.2 : (u : P) ∈ F.P0.comap inc)
    exact (e2 u hg).2 (h ⟨inc u, hg⟩)
  · intro hx
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (O.e j) := hV ▸ hx
    exact ⟨w j y, (he y).symm⟩
  · rintro ⟨y, hy⟩
    have : x ∈ LinearMap.range (O.e j) := ⟨(w j).symm y, (w j).injective (by
      rw [he, LinearEquiv.apply_symm_apply]; exact hy)⟩
    exact hV ▸ this
end GlobalTheory.RealIndexBound
