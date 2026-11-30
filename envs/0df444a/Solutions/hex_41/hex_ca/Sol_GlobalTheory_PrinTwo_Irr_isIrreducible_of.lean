-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Irr.isIrreducible_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:14:08.224132+00:00
-- url     : https://prove2.me/submissions/6335c083-a6bf-4d26-943b-a78a559b1993

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOneStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesZeroOfCoordinateZeroStatement
import Definitions.hex_8d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstantStatement
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateNearInfinityStatement
import Definitions.hex_cf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNoInvariantStatement
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElementStatement
import Definitions.hex_34.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExistsStatement
import Definitions.hex_73.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspaceStatement
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpanStatement
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpanStatement
import Definitions.hex_0a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnram
import Theorems.hex_8d.hex_66.Thm_GlobalTheory_PrinTwo_Irr_isEvRad_coord
import Theorems.hex_7d.hex_4d.Thm_GlobalTheory_PrinTwo_Irr_isCS_coord
import Theorems.hex_71.hex_7a.Thm_GlobalTheory_PrinTwo_Irr_eta_eq
import Theorems.hex_75.hex_f9.Thm_GlobalTheory_PrinTwo_bchar_ne_zero
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_59.hex_83.Thm_GlobalTheory_PrinTwo_coord_nU
import Theorems.hex_f7.hex_52.Thm_GlobalTheory_PrinTwo_coord_tD
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_08.hex_6b.Thm_GlobalTheory_PrinTwo_ev_act
import Theorems.hex_cc.hex_d9.Thm_GlobalTheory_PrinTwo_ev_act_bor_one
import Theorems.hex_92.hex_b9.Thm_GlobalTheory_PrinTwo_ev_sub
import Theorems.hex_e1.hex_f4.Thm_GlobalTheory_PrinTwo_ext_ev
import Theorems.hex_5c.hex_98.Thm_GlobalTheory_PrinTwo_nL_eq
import Theorems.hex_0f.hex_67.Thm_GlobalTheory_PrinTwo_tD_inv_eq
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
import Theorems.hex_81.hex_60.Thm_GlobalTheory_PrinTwo_wE_mul_wE
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PrinTwo
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Irr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 4000000
namespace GlobalTheory.PrinTwo.Irr
theorem _root_.solution
    (hnt : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (μ₁ μ₂ : kˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram μ₁ → GlobalTheory.SplitWeil.IsUnram μ₂ → ∃ f : GlobalTheory.PrinTwo.PSp μ₁ μ₂, GlobalTheory.PrinTwo.ev f 1 ≠ 0) (hinj : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (μ₁ μ₂ : kˣ →* ℂˣ) (f : GlobalTheory.PrinTwo.PSp μ₁ μ₂), GlobalTheory.PrinTwo.ev f 1 = 0 → (∀ x : k, GlobalTheory.PrinTwo.coord f x = 0) → f = 0) (hlc : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (μ₁ μ₂ : kˣ →* ℂˣ) (f : GlobalTheory.PrinTwo.PSp μ₁ μ₂), GlobalTheory.PrinTwo.IsLC (GlobalTheory.PrinTwo.coord f)) (hasy : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (μ₁ μ₂ : kˣ →* ℂˣ) (f : GlobalTheory.PrinTwo.PSp μ₁ μ₂), ∃ R : kˣ, ∀ x : kˣ, ValuativeRel.valuation k (R : k) < ValuativeRel.valuation k (x : k) → GlobalTheory.PrinTwo.coord f x = GlobalTheory.PrinTwo.bchar μ₁ μ₂ (-x⁻¹) x * GlobalTheory.PrinTwo.ev f 1) (hnf : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (μ₁ μ₂ : kˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram μ₁ → GlobalTheory.SplitWeil.IsUnram μ₂ → μ₂ ≠ μ₁ * GlobalTheory.SmGL.absPow k 1 → ∀ f : GlobalTheory.PrinTwo.PSp μ₁ μ₂, (∀ x : k, GlobalTheory.PrinTwo.psRep μ₁ μ₂ (GlobalTheory.PrinTwo.nU x) f = f) → f = 0)
    (hrad : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)), (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → (∀ Φ ∈ W, ∀ a : kˣ, (fun x => Φ (a * x)) ∈ W) → ∀ Φ ∈ W, Φ ≠ 0 → GlobalTheory.PrinTwo.IsLC Φ → GlobalTheory.PrinTwo.IsCS Φ → ∃ R ∈ W, GlobalTheory.PrinTwo.IsLC R ∧ GlobalTheory.PrinTwo.IsCS R ∧ R 0 ≠ 0 ∧ ∀ (u : kˣ) (x : k), ValuativeRel.valuation k (u : k) = 1 → R (u * x) = R x) (hone : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)), (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → ∀ R ∈ W, GlobalTheory.PrinTwo.IsLC R → GlobalTheory.PrinTwo.IsCS R → R 0 ≠ 0 → (∀ (u : kˣ) (x : k), ValuativeRel.valuation k (u : k) = 1 → R (u * x) = R x) → ∃ (y : k) (r : kˣ) (c : ℂ), c ≠ 0 ∧ ValuativeRel.valuation k (r : k) < ValuativeRel.valuation k y ∧ c • GlobalTheory.PrinTwo.elemDiff 0 y r ∈ W) (hall : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)), (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → (∀ Φ ∈ W, ∀ a : kˣ, (fun x => Φ (a * x)) ∈ W) → ∀ (y : k) (r : kˣ) (c : ℂ), c ≠ 0 → ValuativeRel.valuation k (r : k) < ValuativeRel.valuation k y → c • GlobalTheory.PrinTwo.elemDiff 0 y r ∈ W → GlobalTheory.PrinTwo.elemSpan k ≤ W) (hdiff : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Φ : k → ℂ), GlobalTheory.PrinTwo.IsLC Φ → GlobalTheory.PrinTwo.IsEvRad Φ → ∀ y : k, (fun x => Φ (x + y) - Φ x) ∈ GlobalTheory.PrinTwo.elemSpan k) (hdil : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Φ : k → ℂ), GlobalTheory.PrinTwo.IsLC Φ → GlobalTheory.PrinTwo.IsCS Φ → ∀ a : kˣ, (fun x => Φ (a * x) - ((GlobalTheory.SmGL.absPow k 1 a : ℂˣ) : ℂ)⁻¹ * Φ x) ∈ GlobalTheory.PrinTwo.elemSpan k)
    {μ₁ μ₂ : kˣ →* ℂˣ} (h₁ : IsUnram μ₁) (h₂ : IsUnram μ₂) (hne₁ : μ₁ ≠ μ₂ * absPow k 1)
    (hne₂ : μ₂ ≠ μ₁ * absPow k 1) : (psRep μ₁ μ₂).IsIrreducible := by
  obtain ⟨f₀, hf₀⟩ := hnt k μ₁ μ₂ h₁ h₂
  have hev_nU : ∀ (ψ : PSp μ₁ μ₂) (y : k), ev (psRep μ₁ μ₂ (nU y) ψ) 1 = ev ψ 1 := fun ψ y => by
    rw [nU, ev_act_bor_one, bchar_one, one_mul]
  have key : ∀ U : Subrepresentation (psRep μ₁ μ₂), U ≠ ⊥ → U = ⊤ := by
    intro U hU
    have hU' : U.toSubmodule ≠ ⊥ := fun h => hU (Subrepresentation.toSubmodule_injective h)
    obtain ⟨f, hfU, hf0⟩ := (Submodule.ne_bot_iff _).1 hU'
    have hex : ∃ y, psRep μ₁ μ₂ (nU y) f ≠ f := by
      by_contra hc
      push_neg at hc
      exact hf0 (hnf k μ₁ μ₂ h₁ h₂ hne₂ f hc)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨g, hg⟩ : ∃ g, g = psRep μ₁ μ₂ (nU y) f - f := ⟨_, rfl⟩
    have hgU : g ∈ U.toSubmodule := hg ▸ U.toSubmodule.sub_mem (U.apply_mem_toSubmodule _ hfU) hfU
    have hg0 : g ≠ 0 := hg ▸ sub_ne_zero.2 hy
    have hg1 : ev g 1 = 0 := by rw [hg, ev_sub, hev_nU, sub_self]
    obtain ⟨W, memW, memW'⟩ : ∃ W : Submodule ℂ (k → ℂ),
        (∀ h, h ∈ U.toSubmodule → ev h 1 = 0 → coord h ∈ W) ∧
        (∀ Φ ∈ W, ∃ h ∈ U.toSubmodule, ev h 1 = 0 ∧ coord h = Φ) := by
      refine ⟨(U.toSubmodule ⊓ LinearMap.ker (evL μ₁ μ₂ 1)).map (coordL μ₁ μ₂), fun h hU h1 =>
        Submodule.mem_map.2 ⟨h, ⟨hU, by simpa using h1⟩, rfl⟩, fun Φ hΦ => ?_⟩
      obtain ⟨h, ⟨hhU, hh1⟩, rfl⟩ := Submodule.mem_map.1 hΦ
      exact ⟨h, hhU, by simpa using hh1, rfl⟩
    have hWt : ∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W := by
      intro Φ hΦ y
      obtain ⟨h, hhU, hh1', rfl⟩ := memW' Φ hΦ
      have : (fun x => coord h (x + y)) = coord (psRep μ₁ μ₂ (nU y) h) :=
        funext fun x => (coord_nU h y x).symm
      rw [this]
      exact memW _ (U.apply_mem_toSubmodule _ hhU) (by rw [hev_nU, hh1'])
    have hWd : ∀ Φ ∈ W, ∀ a : kˣ, (fun x => Φ (a * x)) ∈ W := by
      intro Φ hΦ a
      obtain ⟨h, hhU, hh1', rfl⟩ := memW' Φ hΦ
      have : (fun x => coord h (a * x)) =
          (bchar μ₁ μ₂ 1 a⁻¹)⁻¹ • coord (psRep μ₁ μ₂ (tD a⁻¹ 1) h) := by
        funext x
        rw [Pi.smul_apply, coord_tD, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (bchar_ne_zero _ _ _ _),
          one_mul]
        congr 1
        simp [mul_comm]
      rw [this]
      refine W.smul_mem _ (memW _ (U.apply_mem_toSubmodule _ hhU) ?_)
      rw [tD, ev_act_bor_one, hh1', mul_zero]
    have hΦ₀ : coord g ∈ W := memW g hgU hg1
    have hcg : coord g ≠ 0 := fun h => hg0 (hinj k μ₁ μ₂ g hg1 (fun x => congrFun h x))
    obtain ⟨R, hRW, hRlc, hRcs, hR0, hRrad⟩ :=
      hrad k W hWt hWd _ hΦ₀ hcg (hlc k μ₁ μ₂ g) (isCS_coord hasy g hg1)
    have hone' : ∃ (y : k) (r : kˣ) (c : ℂ), c ≠ 0 ∧ valuation k (r : k) < valuation k y ∧ c • elemDiff 0 y r ∈ W :=
      hone k W hWt R hRW hRlc hRcs hR0 hRrad
    obtain ⟨y₀, r₀, c₀, hc₀, hr₀, hmem⟩ := hone'
    have hspan : elemSpan k ≤ W := hall k W hWt hWd y₀ r₀ c₀ hc₀ hr₀ hmem
    have hK : ∀ h : PSp μ₁ μ₂, ev h 1 = 0 → coord h ∈ elemSpan k → h ∈ U.toSubmodule := by
      intro h h1 hs
      have hs' : coord h ∈ W := hspan hs
      obtain ⟨h', h'U, h'1', hh'⟩ := memW' (coord h) hs'
      have hd : h - h' = 0 := hinj k μ₁ μ₂ _ (by rw [ev_sub, h1, h'1', sub_self]) (fun x => by
        have := congrFun hh' x
        rw [coord, ev_sub, ← coord, ← coord, this, sub_self])
      rw [sub_eq_zero.1 hd]
      exact h'U
    have hN : ∀ (y : k) (ψ : PSp μ₁ μ₂), psRep μ₁ μ₂ (nU y) ψ - ψ ∈ U.toSubmodule := by
      intro y ψ
      refine hK _ (by rw [ev_sub, hev_nU, sub_self]) ?_
      have : coord (psRep μ₁ μ₂ (nU y) ψ - ψ) = fun x => coord ψ (x + y) - coord ψ x := funext fun x => by
        rw [coord, ev_sub, ← coord, ← coord, coord_nU]
      rw [this]
      exact hdiff k _ (hlc k μ₁ μ₂ ψ) (isEvRad_coord hasy h₁ h₂ ψ) y
    have hwE : ∀ ψ : PSp μ₁ μ₂, psRep μ₁ μ₂ wE (psRep μ₁ μ₂ wE ψ) = ψ := fun ψ => by
      rw [← Module.End.mul_apply, ← map_mul, wE_mul_wE, map_one, Module.End.one_apply]
    have hNL : ∀ (y : k) (ψ : PSp μ₁ μ₂), psRep μ₁ μ₂ (nL y) ψ - ψ ∈ U.toSubmodule := by
      intro y ψ
      have e : psRep μ₁ μ₂ (nL y) ψ = psRep μ₁ μ₂ wE (psRep μ₁ μ₂ (nU y) (psRep μ₁ μ₂ wE ψ)) :=
        ext_ev fun x => by simp only [ev_act, nL_eq, mul_assoc]
      have h3 := U.apply_mem_toSubmodule wE (hN y (psRep μ₁ μ₂ wE ψ))
      have h4 : psRep μ₁ μ₂ wE (psRep μ₁ μ₂ (nU y) (psRep μ₁ μ₂ wE ψ) - psRep μ₁ μ₂ wE ψ) =
          psRep μ₁ μ₂ (nL y) ψ - ψ :=
        (LinearMap.map_sub (psRep μ₁ μ₂ wE) _ _).trans (congrArg₂ HSub.hSub e.symm (hwE ψ))
      exact (congrArg (· ∈ U.toSubmodule) h4).mp h3
    have hmul : ∀ g₁ g₂ : GL (Fin (1 + 1)) k, (∀ ψ : PSp μ₁ μ₂, psRep μ₁ μ₂ g₁ ψ - ψ ∈ U.toSubmodule) →
        (∀ ψ : PSp μ₁ μ₂, psRep μ₁ μ₂ g₂ ψ - ψ ∈ U.toSubmodule) → ∀ ψ : PSp μ₁ μ₂, psRep μ₁ μ₂ (g₁ * g₂) ψ - ψ ∈ U.toSubmodule := by
      intro g₁ g₂ h1 h2 ψ
      have : psRep μ₁ μ₂ (g₁ * g₂) ψ - ψ =
          (psRep μ₁ μ₂ g₁ (psRep μ₁ μ₂ g₂ ψ) - psRep μ₁ μ₂ g₂ ψ) + (psRep μ₁ μ₂ g₂ ψ - ψ) := by
        have e : psRep μ₁ μ₂ (g₁ * g₂) ψ = psRep μ₁ μ₂ g₁ (psRep μ₁ μ₂ g₂ ψ) :=
          ext_ev fun x => by simp only [ev_act, mul_assoc]
        exact (congrArg (· - ψ) e).trans (by abel)
      rw [this]
      exact U.toSubmodule.add_mem (h1 _) (h2 _)
    have hT : ∀ (a : kˣ) (ψ : PSp μ₁ μ₂), psRep μ₁ μ₂ (tD a a⁻¹) ψ - ψ ∈ U.toSubmodule := by
      intro a
      rw [tD_inv_eq]
      exact hmul _ _ (hmul _ _ (hmul _ _ (hN _) (hNL _)) (hN _)) (hmul _ _ (hmul _ _ (hN _) (hNL _)) (hN _))
    have hV₀ : ∀ φ : PSp μ₁ μ₂, ev φ 1 = 0 → φ ∈ U.toSubmodule := by
      intro φ hφ
      by_contra hφU
      apply hne₁
      refine MonoidHom.ext fun a => ?_
      obtain ⟨η, hη⟩ : ∃ η : ℂ, η = bchar μ₁ μ₂ a⁻¹ a * ((absPow k 1 (a⁻¹ * a⁻¹) : ℂˣ) : ℂ)⁻¹ := ⟨_, rfl⟩
      have h2 : psRep μ₁ μ₂ (tD a a⁻¹) φ - η • φ ∈ U.toSubmodule := by
        refine hK _ (by rw [ev_sub, ev_smul, tD, ev_act_bor_one, hφ, mul_zero, mul_zero, sub_self]) ?_
        have : coord (psRep μ₁ μ₂ (tD a a⁻¹) φ - η • φ) = bchar μ₁ μ₂ a⁻¹ a •
            fun x => coord φ (((a⁻¹ * a⁻¹ : kˣ) : k) * x) -
              ((absPow k 1 (a⁻¹ * a⁻¹) : ℂˣ) : ℂ)⁻¹ * coord φ x := funext fun x => by
          rw [coord, ev_sub, ev_smul, ← coord, ← coord, coord_tD, Pi.smul_apply, smul_eq_mul, hη]
          rw [mul_sub, ← mul_assoc]
          congr 2
          push_cast
          ring
        rw [this]
        exact (elemSpan k).smul_mem _ (hdil k _ (hlc k μ₁ μ₂ φ) (isCS_coord hasy φ hφ) _)
      have h3 : (η - 1) • φ ∈ U.toSubmodule := by
        have := U.toSubmodule.sub_mem (hT a φ) h2
        have e3 : psRep μ₁ μ₂ (tD a a⁻¹) φ - φ - (psRep μ₁ μ₂ (tD a a⁻¹) φ - η • φ) = (η - 1) • φ := by
          rw [sub_smul, one_smul]; abel
        exact (congrArg (· ∈ U.toSubmodule) e3).mp this
      have h4 : η = 1 := by
        by_contra hne
        apply hφU
        have := U.toSubmodule.smul_mem (η - 1)⁻¹ h3
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at this
      rw [hη, eta_eq] at h4
      have h5 : ((μ₂ * absPow k 1) a / μ₁ a : ℂˣ) = 1 := Units.ext h4
      exact (div_eq_one.1 h5).symm
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hcg
    obtain ⟨h, hh⟩ : ∃ h, h = psRep μ₁ μ₂ wE (psRep μ₁ μ₂ (nU x) g) := ⟨_, rfl⟩
    have hhU : h ∈ U.toSubmodule := hh ▸ U.apply_mem_toSubmodule _ (U.apply_mem_toSubmodule _ hgU)
    have hh1 : ev h 1 ≠ 0 := by
      rw [hh, ev_act, ev_act, one_mul]
      exact hx
    apply Subrepresentation.toSubmodule_injective
    refine eq_top_iff.2 fun ψ _ => ?_
    have hψ : ψ - (ev ψ 1 / ev h 1) • h ∈ U.toSubmodule :=
      hV₀ _ (by rw [ev_sub, ev_smul, div_mul_cancel₀ _ hh1, sub_self])
    have := U.toSubmodule.add_mem hψ (U.toSubmodule.smul_mem (ev ψ 1 / ev h 1) hhU)
    rwa [sub_add_cancel] at this
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hf₀ ?_⟩, eq_bot_or_eq_top := fun U => or_iff_not_imp_left.2 (key U) }
  have hm : f₀ ∈ (⊤ : Subrepresentation (psRep μ₁ μ₂)).toSubmodule := Submodule.mem_top
  rw [← h] at hm
  have h0 : f₀ = 0 := (Submodule.mem_bot ℂ).1 hm
  rw [h0]
  exact map_zero (evL μ₁ μ₂ 1)
end GlobalTheory.PrinTwo.Irr
