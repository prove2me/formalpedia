-- Prove2me | solution 1 for GlobalTheory.HL.FrameLift.lift_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:41:24.704693+00:00
-- url     : https://prove2.me/submissions/f45ca2a2-badc-4f2f-8dad-7762825a3cac

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerIsometry
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualInterSelfDualHermitianLatticeSubspace
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Theorems.hex_ce.hex_fc.Thm_GlobalTheory_HL_FrameLift_hf_sum_l
import Theorems.hex_9b.hex_ae.Thm_GlobalTheory_HL_FrameLift_hf_sum_r
import Theorems.hex_f8.hex_54.Thm_GlobalTheory_HL_FrameLift_sum_mem_O
import Theorems.hex_e7.hex_09.Thm_GlobalTheory_HL_FrameLift_exists_move
import Theorems.hex_86.hex_4a.Thm_GlobalTheory_HL_FrameLift_core
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_26.Thm_GlobalTheory_HL_DualInter_dual_inter
import Theorems.hex_6d.hex_86.Thm_GlobalTheory_HL_Eichler_hf_cj
import Theorems.hex_72.hex_87.Thm_GlobalTheory_HL_Eichler_hf_smul_r
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_HL_Eichler_hf_sub_l
import Theorems.hex_29.hex_89.Thm_GlobalTheory_HL_Eichler_hf_sub_r
import Theorems.hex_fc.hex_e8.Thm_GlobalTheory_HL_FrameOnto_exists_dual
import Theorems.hex_39.hex_27.Thm_GlobalTheory_UnramOrder_order_facts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.FrameLift
open GlobalTheory.HL.Eichler GlobalTheory.HL.FrameOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable (g : Fin (r + 1) → S.V) (gs : Fin r → S.V) (T : Fˣ)
  (gram : ∀ a b, hf L S.Hm (g a) (g b) =
    if a = Fin.last r ∧ b = Fin.last r then -algebraMap F E T else 0)
  (dual : ∀ a j, hf L S.Hm (g a) (gs j) = if a = j.castSucc then 1 else 0)
  (iso : ∀ i j, hf L S.Hm (gs i) (gs j) = 0)
include gram dual iso
namespace GlobalTheory.HL.FrameLift
theorem _root_.solution [IsNonarchimedeanLocalField F] [CharZero F] (Λ : Submodule L.O S.V)
    (hΛ : IsSD L S.Hm Λ) (n : S.GLV) (hn : n ∈ S.Nof g)
    (hprim : ∀ x, (x ∈ Λ ∧ x ∈ S.spanTo g (r + 1)) ↔
      x ∈ Submodule.span L.O (Set.range fun b => n (g b))) :
    ∃ A, S.IsInner g gs A ∧ ∃ n₁ ∈ S.Nof g, (∀ b, n₁ (g b) = n (g b)) ∧ Λ = n₁ • S.stdLat g gs A := by
  obtain ⟨htr, -, -, hpid, -⟩ := GlobalTheory.UnramOrder.order_facts L S.ϖ S.ϖ_irr
  obtain ⟨σ, hσ, hσ1⟩ := htr 1
  have hσ2 : σ + L.cj σ = 1 := by simpa using hσ1
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, hf L S.Hm x y ∈ L.O := fun x hx y hy => (hΛ.2 y).2 hy x hx
  have hni : ∀ a b, hf L S.Hm (n a) (n b) = hf L S.Hm a b := hn.1.1
  choose u hu using exists_dual S g gs T gram dual
  have hli : LinearIndependent E g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun v => hf L S.Hm v (u j)) hc
    simpa [hf_sum_l, hf_smul_l, hu, show hf L S.Hm 0 (u j) = 0 by simp [hf]] using this
  have hY : S.spanTo g (r + 1) = Submodule.span E (Set.range g) := by
    unfold Frames.spanTo
    congr 1
    ext x
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩⟩
  have hng : ∀ b, n (g b) ∈ Λ ∧ n (g b) ∈ S.spanTo g (r + 1) := fun b =>
    (hprim _).2 (Submodule.subset_span ⟨b, rfl⟩)
  obtain ⟨-, -, h3, -⟩ := GlobalTheory.HL.DualInter.dual_inter L S.Hm S.herm Λ hΛ _ g hli
  have hc : ∀ j, ∃ c, n c ∈ Λ ∧ ∀ b, hf L S.Hm (g b) c = if b = j then 1 else 0 := by
    intro j
    obtain ⟨a, ha, ha'⟩ := (h3 (n (u j))).1 (by
      intro x hx hx'
      have hx2 := (hprim x).1 ⟨hx, hY ▸ hx'⟩
      clear hx hx'
      induction hx2 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [hni, hu]
        split_ifs
        exacts [one_mem _, zero_mem _]
      | zero => simp [hf]
      | add x y _ _ hx hy => rw [hf_add_l]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [Subring.smul_def, hf_smul_l]; exact mul_mem c.2 hx)
    refine ⟨n.symm a, by simpa using ha, fun b => ?_⟩
    have h0 := ha' _ (hY ▸ (hng b).2)
    rw [hf_sub_l, hni, sub_eq_zero] at h0
    rw [← hni, LinearEquiv.apply_symm_apply, ← hf_cj L S.herm.1, ← h0, hf_cj L S.herm.1, hu]
  choose c hcΛ hc using hc
  have gram0 : ∀ (i : Fin (r + 1)) (j : Fin r), hf L S.Hm (g i) (g j.castSucc) = 0 := fun i j => by
    rw [gram, if_neg]; simp
  have hc' : ∀ j b, hf L S.Hm (c j) (g b) = if b = j then 1 else 0 := fun j b => by
    rw [← hf_cj L S.herm.1, hc]
    by_cases h : b = j <;> simp [h]
  set y : Fin r → S.V := fun j => c j.castSucc -
    ∑ i : Fin r, (σ * hf L S.Hm (c j.castSucc) (c i.castSucc)) • g i.castSucc with hy
  have dy : ∀ a j, hf L S.Hm (g a) (y j) = if a = j.castSucc then 1 else 0 := fun a j => by
    simp [hy, hf_sub_r, hf_sum_r, hf_smul_r, gram0, hc]
  have iy : ∀ i j, hf L S.Hm (y i) (y j) = 0 := fun i j => by
    have e1 : hf L S.Hm (y i) (y j) = hf L S.Hm (c i.castSucc) (y j) -
        σ * hf L S.Hm (c i.castSucc) (c j.castSucc) := by
      change hf L S.Hm (c i.castSucc - ∑ l : Fin r,
        (σ * hf L S.Hm (c i.castSucc) (c l.castSucc)) • g l.castSucc) (y j) = _
      simp [hf_sub_l, hf_sum_l, hf_smul_l, dy]
    have e2 : hf L S.Hm (c i.castSucc) (y j) = hf L S.Hm (c i.castSucc) (c j.castSucc) -
        L.cj σ * hf L S.Hm (c i.castSucc) (c j.castSucc) := by
      simp [hy, hf_sub_r, hf_sum_r, hf_smul_r, hc', hf_cj L S.herm.1]
    rw [e1, e2]
    linear_combination (-hf L S.Hm (c i.castSucc) (c j.castSucc)) * hσ2
  have hyΛ : ∀ j, n (y j) ∈ Λ := fun j => by
    simp only [hy, map_sub, map_sum, map_smul]
    refine sub_mem (hcΛ _) (sum_mem_O S _ _ (fun i => mul_mem hσ ?_) fun i => (hng _).1)
    rw [← hni]; exact hint _ (hcΛ _) _ (hcΛ _)
  obtain ⟨m, hm, hmg, hmy⟩ := exists_move S g gs T gram dual iso y dy iy r
  have hN : n * m ∈ S.Nof g := mul_mem hn hm
  have hNi : ∀ a b, hf L S.Hm ((n * m) a) ((n * m) b) = hf L S.Hm a b := hN.1.1
  have hmi : ∀ a b, hf L S.Hm (m a) (m b) = hf L S.Hm a b := hm.1.1
  have hmem : ∀ x, x ∈ (n * m)⁻¹ • Λ ↔ (n * m) x ∈ Λ := fun x => by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have : (n * m) ((n * m)⁻¹ • b) = b := (n * m).apply_symm_apply b
      rwa [this]
    · intro h
      exact ⟨_, h, (n * m).symm_apply_apply x⟩
  obtain ⟨A, hA, hA'⟩ := core S g gs T gram dual iso ((n * m)⁻¹ • Λ) (hΛ.1.1.map _)
    (fun z => by
      rw [hmem, ← hΛ.2]
      refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
      · have := h ((n * m).symm x) ((hmem _).2 (by simpa using hx))
        rwa [← hNi, LinearEquiv.apply_symm_apply] at this
      · rw [← hNi]; exact h _ ((hmem _).1 hx))
    (fun b => (hmem _).2 (by change n (m (g b)) ∈ Λ; rw [hmg]; exact (hng b).1))
    (fun j => (hmem _).2 (by change n (m (gs j)) ∈ Λ; rw [hmy j j.2]; exact hyΛ j))
    (m.symm (c (Fin.last r)))
    ((hmem _).2 (by
      change n (m (m.symm _)) ∈ Λ
      rw [LinearEquiv.apply_symm_apply]; exact hcΛ _))
    (fun b => by rw [← hmi, hmg, LinearEquiv.apply_symm_apply, hc])
  refine ⟨A, hA, n * m, hN, fun b => ?_, ?_⟩
  · change n (m (g b)) = _
    rw [hmg]
  · rw [← hA', smul_inv_smul]
end GlobalTheory.HL.FrameLift
