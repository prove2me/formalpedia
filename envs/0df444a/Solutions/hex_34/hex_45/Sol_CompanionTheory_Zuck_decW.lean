-- Prove2me | solution 1 for CompanionTheory.Zuck.decW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:15:09.141646+00:00
-- url     : https://prove2.me/submissions/0cb0fa40-b3a1-46c4-a8fb-be54c373e0ad

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_5e.hex_05.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ShiftApply
import Theorems.hex_10.hex_d6.Thm_CompanionTheory_Zuck_dec_iso
import Theorems.hex_90.hex_d3.Thm_CompanionTheory_Zuck_shift_apply
import Theorems.hex_69.hex_9e.Thm_CompanionTheory_Zuck_gap_shift
import Theorems.hex_d5.hex_a0.Thm_CompanionTheory_Zuck_near
import Theorems.hex_69.hex_81.Thm_CompanionTheory_Zuck_ind_le
import Theorems.hex_bb.hex_64.Thm_CompanionTheory_Zuck_addSet_inj
import Theorems.hex_b2.hex_54.Thm_CompanionTheory_Zuck_iso_of
import Theorems.hex_fd.hex_06.Thm_CompanionTheory_Zuck_decV
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_d8.hex_4a.Thm_CompanionTheory_Zuck_hom_cas
import Theorems.hex_5a.hex_74.Thm_CompanionTheory_Zuck_mAct_apply
import Theorems.hex_f1.hex_eb.Thm_CompanionTheory_Zuck_mAct_mul
import Theorems.hex_29.hex_4b.Thm_CompanionTheory_Zuck_mAct_one
import Theorems.hex_74.hex_b2.Thm_CompanionTheory_Zuck_mAct_smul
import Theorems.hex_d9.hex_4f.Thm_CompanionTheory_Zuck_mAct_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply



set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam)
open PI.ZuckTensor (GapAtLeast)
variable {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace CompanionTheory.Zuck
theorem _root_.solution (S : Steps) (Lb : Lib t) (hk : 1 ≤ k) : ∀ (l : ℕ) {μ : Fin (2 * r + k + 1) → ℝ} {U : URep k r} {h : ℝ},
    U.R.IsDS ε μ → GapAtLeast ε μ h → t _ ε + (((2 * r + k + 1) ^ 2 + 2 : ℕ) : ℝ) + 1 + l < h →
    (∀ a c, a < c → (l : ℝ) + 1 ≤ μ a - μ c) →
    ∀ T : Sub (2 * r + k + 1) l → URep k r, (∀ I, (T I).R.IsDS ε (addSet μ I.1)) →
    ∃ io pr, IsDec (N := M) IsHom (wedge k r l, U) (fun I => one (T I)) io pr
  | 0, μ, U, h, hU, hg, ht, _, T, hT => by
    have C := S.homCat k r
    have h1 : (1 : ℝ) ≤ (((2 * r + k + 1) ^ 2 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hI : ∀ I : Sub (2 * r + k + 1) 0, I = ⟨∅, rfl⟩ := fun I => Subtype.ext (Finset.card_eq_zero.1 I.2)
    have : Unique (Sub (2 * r + k + 1) 0) := ⟨⟨⟨∅, rfl⟩⟩, hI⟩
    have hc : ∀ (g : Mx k r) I J, cmp 0 g I J = 1 := fun g I J => Matrix.det_isEmpty
    refine dec_iso C (T := fun _ => one U) ⟨fun _ => mAct (Matrix.of fun _ _ => 1), fun _ => mAct (Matrix.of fun _ _ => 1),
      fun _ => S.matHom k r _ _ U _ fun g _ => ?_, fun _ => S.matHom k r _ _ U _ fun g _ => ?_, ?_, fun _ => ?_,
      fun I J hIJ => absurd (Subsingleton.elim I J) hIJ⟩ fun I => iso_of S Lb hU ?_ hg (by rw [Nat.cast_zero] at ht; linarith)
    · ext I u; simp [Matrix.mul_apply, hc]
    · ext u I; simp [Matrix.mul_apply, hc]
    · refine LinearMap.ext fun x => funext fun I => ?_
      simp [mAct_apply, Subsingleton.elim default I]
    · refine LinearMap.ext fun x => funext fun u => ?_
      simp [mAct_apply]
    · have e : addSet μ I.1 = μ := by rw [hI I]; funext a; simp [addSet]
      simpa only [e] using hT I
  | m + 1, μ, U, h, hU, hg, ht, hD, T, hT => by
    classical
    have C := S.homCat k r
    have h1 : (1 : ℝ) ≤ (((2 * r + k + 1) ^ 2 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [Nat.cast_succ m] at ht hD
    let P := {ν : Fin (2 * r + k + 1) → ℝ // IsHCParam ν ∧ GapAtLeast ε ν (h - ((m + 1 : ℕ) : ℝ))}
    have hex : ∀ ν : P, ∃ V : URep k r, V.R.IsDS ε ν.1 := fun ν => by
      obtain ⟨R', hR'⟩ := Lb.exist k r ε μ ν.1 U.R _ hU ν.2.1 ν.2.2 (by push_cast; linarith)
      exact ⟨mkU R' hR', hR'⟩
    choose V hV using hex
    have nr : ∀ {ν : Fin (2 * r + k + 1) → ℝ}, (∀ a, ∃ x : ℕ, x ≤ m + 1 ∧ ν a = μ a + x) →
        IsHCParam ν ∧ GapAtLeast ε ν (h - ((m + 1 : ℕ) : ℝ)) := fun hx =>
      have := near hU.1 hg hD (m + 1) (by push_cast; linarith) hx
      ⟨this.1, this.2.1⟩
    have hJ : ∀ (J : Sub (2 * r + k + 1) m) a, ∃ x : ℕ, x ≤ m ∧ addSet μ J.1 a = μ a + x := fun J a =>
      ⟨_, ind_le J a, by simp [addSet]⟩
    have hs : ∀ (s a : Fin (2 * r + k + 1)), ∃ x : ℕ, x ≤ 1 ∧ shift false μ s a = μ a + x := fun s a =>
      ⟨if a = s then 1 else 0, by split_ifs <;> simp, by rw [shift_apply]; simp⟩
    let pJ : Sub (2 * r + k + 1) m → P := fun J => ⟨addSet μ J.1, nr fun a =>
      let ⟨x, h1, h2⟩ := hJ J a; ⟨x, by omega, h2⟩⟩
    let ps : Fin (2 * r + k + 1) → P := fun s => ⟨shift false μ s, nr fun a =>
      let ⟨x, h1, h2⟩ := hs s a; ⟨x, by omega, h2⟩⟩
    let par : Sub (2 * r + k + 1) m × Fin (2 * r + k + 1) → P := fun p =>
      ⟨addSet μ p.1.1 + Pi.single p.2 1, nr fun a =>
        ⟨(if a ∈ p.1.1 then 1 else 0) + (if a = p.2 then 1 else 0),
          add_le_add (ind_le p.1 a) (by split_ifs <;> simp), by simp [addSet, Pi.single_apply, add_assoc]⟩⟩
    let e : Sub (2 * r + k + 1) (m + 1) → P := fun I => ⟨addSet μ I.1, nr fun a => ⟨_, ind_le I a, by simp [addSet]⟩⟩
    have cs := fun ν : P => (S.casDS S.infChar k r ε _ (V ν) hk (hV ν) (triv k r)).2
    obtain ⟨hd1, hd2⟩ := S.decTens k r (wedge k r m) (vr k r false) U (S.okWedge k r m) (S.okVr k r false)
    obtain ⟨io₁, pr₁, D₁, e₁⟩ := hd1 _ _ (fun J => V (pJ J)) (fun p => V (par p)) (fun J => (casG (pJ J).1 : ℂ))
      (solution S Lb hk m hU hg (by linarith) (fun a c hac => by linarith [hD a c hac]) _ fun J => hV (pJ J))
      (fun J => decV S Lb hk false (hV (pJ J)) (near hU.1 hg hD m (by linarith) (hJ J)).2.1 (by linarith) _
        fun s => hV (par (J, s)))
      fun J => cs (pJ J)
    obtain ⟨io₂, pr₂, D₂, e₂⟩ := hd2 _ _ (fun s => V (ps s)) (fun p => V (par p)) (fun s => (casG (ps s).1 : ℂ))
      (decV S Lb hk false hU hg (by linarith) _ fun s => hV (ps s))
      (fun s => solution S Lb hk m (hV (ps s)) (gap_shift hg false s) (by linarith)
        (fun a c hac => by
          have := (near hU.1 hg hD 1 (by push_cast; linarith) (hs s)).2.2 a c hac
          push_cast at this
          show _ ≤ shift false μ s a - shift false μ s c
          linarith) _
        fun J => by
          have e' : addSet (ps s).1 J.1 = (par (J, s)).1 := by
            funext a; simp [ps, par, addSet, shift]; ring
          rw [e']; exact hV (par (J, s)))
      fun s => cs (ps s)
    obtain ⟨hint, hjj⟩ := S.wedgeInt (2 * r + k + 1) m
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    obtain ⟨c1, c2⟩ := S.count (2 * r + k + 1) m μ fun a c hac => by linarith [hD a c hac]
    have okX := S.okTens k r _ _ (S.okWedge k r m) (S.okVr k r false)
    refine dec_iso C (S.decOfTrace _ _ _ C P (fun ν => one (V ν))
      (S.schur S.infChar k r ε P (fun ν => ν.1) V Subtype.val_injective hV) _ par
      ((wedge k r m).tens (vr k r false), U) (wedge k r (m + 1), U) io₁ io₂ pr₁ pr₂ D₁ D₂
      (cas _) (cas1 _ _ U) (cas2 _ _ U) _ _ (fun ν => (casG ν.1 : ℂ)) (2 - (casG μ : ℂ)) (2 * ((m : ℂ) + 1)) e₁ e₂
      (fun ν i hi => LinearMap.ext fun x => ?_)
      (mAct (jW _ m)) (mAct (((m : ℂ) + 1)⁻¹ • (jW _ m)ᵀ))
      (S.matHom k r _ _ U _ fun g _ => (hint g).1)
      (S.matHom k r _ _ U _ fun g _ => ?_) ?_ (mul_ne_zero two_ne_zero hm1) ?_ _ e
      (fun I J hIJ => addSet_inj μ (congrArg Subtype.val hIJ)) (fun I => ?_) (fun ν hν => ?_))
      fun I => iso_of S Lb (hV (e I)) (hT I) (e I).2.2 (by push_cast; linarith)
    · rw [LinearMap.comp_apply, ← hom_cas S.homLie (S.okTriv k r) okX hi, cs ν]
      simp
    · rw [Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg _ (hint g).2
    · rw [← mAct_mul, Matrix.smul_mul, hjj, smul_smul, inv_mul_cancel₀ hm1, one_smul, mAct_one]
    · rw [S.casSplit k r _ _ U (S.okWedge k r m) (S.okVr k r false),
        (S.casDS S.infChar k r ε _ U hk hU _).1, S.wedgeQ, mAct_sub, mAct_one, mAct_mul, mAct_smul,
        LinearMap.comp_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hm1, mul_one, sub_smul, smul_sub]
      abel
    · rw [← c1 I]
      refine Finset.sum_congr (Finset.filter_congr fun p _ => Subtype.ext_iff) fun p _ => ?_
      simp [pJ, ps, e, shift]
    · rw [← c2 ν.1 fun I h0 => hν I (Subtype.ext h0)]
      refine Finset.sum_congr (Finset.filter_congr fun p _ => Subtype.ext_iff) fun p _ => ?_
      simp [pJ, ps, shift]
end CompanionTheory.Zuck
