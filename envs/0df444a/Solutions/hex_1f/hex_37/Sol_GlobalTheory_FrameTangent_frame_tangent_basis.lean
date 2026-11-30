-- Prove2me | solution 1 for GlobalTheory.FrameTangent.frame_tangent_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:21.49283+00:00
-- url     : https://prove2.me/submissions/612b31e8-f0b9-4704-b235-5ebfd7556e38

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Theorems.hex_2b.hex_63.Thm_GlobalTheory_FrameTangent_global_basis_algebra
import Theorems.hex_4e.hex_9c.Thm_GlobalTheory_FrameTangent_isCombAtG_iff
import Theorems.hex_18.hex_31.Thm_GlobalTheory_FrameTangent_smT_zero_ovT
import Theorems.hex_15.hex_60.Thm_GlobalTheory_FrameTangent_isTanAtG_of
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_FrameTangent_isEigAt_iff
import Theorems.hex_82.hex_57.Thm_GlobalTheory_FrameTangent_tv_mkT
import Theorems.hex_96.hex_86.Thm_GlobalTheory_FrameTangent_tv_smul
import Theorems.hex_ca.hex_aa.Thm_GlobalTheory_FrameTangent_tv_actL
import Theorems.hex_13.hex_f5.Thm_GlobalTheory_FrameTangent_tv_comb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.FrameTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FrameTangent
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left), IsTanAt y.x w → ∃! a : Lt1 Dw → S, IsCombAt y.x (m := Fintype.card (Lt1 Dw)) (fun i => y.u ((Fintype.equivFin (Lt1 Dw)).symm i).1 ((Fintype.equivFin (Lt1 Dw)).symm i).2) (fun i => a ((Fintype.equivFin (Lt1 Dw)).symm i)) w := by
  intro E _ _ _ H Dw l Xo c S _ _ y w hw
  classical
  let U : Lt1 Dw → TanM y.x Xo.univ.t.G := fun ℓ => mkT (ovT (y.tan ℓ.1 ℓ.2)) (smT_zero_ovT _)
  let ρ : 𝓞 E →+* Module.End S (TanM y.x Xo.univ.t.G) := actL Xo.univ.t.act
  have hinj : Function.Injective fun τ : E →+* ℂ => embF c τ := by
    intro τ τ' h
    ext x
    exact congrArg (fun f : E →+* c.F => ((f x : c.F) : ℂ)) h
  have hcard : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := NumberField.Embeddings.card E ℂ
  have hU : ∀ σ i (a : 𝓞 E), ρ a (U ⟨σ, i⟩) = algebraMap c.F S (embF c σ (a : E)) • U ⟨σ, i⟩ := by
    intro σ i a
    apply tv_injective
    rw [tv_actL, tv_smul, tv_mkT]
    exact (isEigAt_iff σ (ovT (y.tan σ i))).mp (y.eig σ i) a
  have hb : ∀ σ (V : TanM y.x Xo.univ.t.G), (∀ a : 𝓞 E, ρ a V = algebraMap c.F S (embF c σ (a : E)) • V) →
      ∃! c' : Fin (Dw.mult σ) → S, ∑ i, c' i • U ⟨σ, i⟩ = V := by
    intro σ V hV
    have htan : IsTanAt y.x (tv V).left := isTanAtG_of (tv V) (tv_zero' V)
    have heig : IsEigAt c σ (tv V).left := (isEigAt_iff σ (tv V)).mpr fun a => by
      have h := congrArg tv (hV a)
      rwa [tv_actL, tv_smul] at h
    obtain ⟨c', hc', huniq⟩ := y.basis σ _ htan heig
    refine ⟨c', ?_, fun c'' hc'' => huniq c'' ?_⟩
    · apply tv_injective
      rw [tv_comb]
      apply Over.OverMorphism.ext
      exact (isCombAtG_iff (t := Xo.univ.t) (x0 := y.x) (fun i => ovT (y.tan σ i)) c' (tv V).left).mp hc'
    · refine (isCombAtG_iff (t := Xo.univ.t) (x0 := y.x) (fun i => ovT (y.tan σ i)) c'' (tv V).left).mpr ?_
      exact congrArg Over.Hom.left ((tv_comb (fun i => U ⟨σ, i⟩) c'').symm.trans (congrArg tv hc''))
  have hiff : ∀ a : Lt1 Dw → S,
      IsCombAt y.x (m := Fintype.card (Lt1 Dw))
        (fun i => y.u ((Fintype.equivFin (Lt1 Dw)).symm i).1 ((Fintype.equivFin (Lt1 Dw)).symm i).2)
        (fun i => a ((Fintype.equivFin (Lt1 Dw)).symm i)) w ↔
      ∑ ℓ, a ℓ • U ℓ = mkT (ovT hw) (smT_zero_ovT hw) := by
    intro a
    have hprod : tv (∑ ℓ, a ℓ • U ℓ) = ∏ i : Fin (Fintype.card (Lt1 Dw)),
        smT y.x (a ((Fintype.equivFin (Lt1 Dw)).symm i))
          (ovT (y.tan ((Fintype.equivFin (Lt1 Dw)).symm i).1 ((Fintype.equivFin (Lt1 Dw)).symm i).2)) := by
      rw [tv_comb]
      exact (Equiv.prod_comp (Fintype.equivFin (Lt1 Dw)).symm (fun ℓ => smT y.x (a ℓ) (ovT (y.tan ℓ.1 ℓ.2)))).symm
    refine (isCombAtG_iff (t := Xo.univ.t) (x0 := y.x)
      (fun i => ovT (y.tan ((Fintype.equivFin (Lt1 Dw)).symm i).1 ((Fintype.equivFin (Lt1 Dw)).symm i).2))
      (fun i => a ((Fintype.equivFin (Lt1 Dw)).symm i)) w).trans ⟨fun h => ?_, fun h => ?_⟩
    · apply tv_injective
      rw [tv_mkT, hprod]
      exact Over.OverMorphism.ext h
    · have h' := congrArg (fun V => (tv V).left) h
      simp only [hprod, tv_mkT] at h'
      exact h'
  obtain ⟨a, ha, huniq⟩ := global_basis_algebra (fun τ : E →+* ℂ => embF c τ) hinj hcard ρ U hU hb
    (mkT (ovT hw) (smT_zero_ovT hw))
  exact ⟨a, (hiff a).mpr ha, fun a' ha' => huniq a' ((hiff a').mp ha')⟩
end GlobalTheory.FrameTangent
