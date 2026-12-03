-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.ColumnLift.colLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:09.264707+00:00
-- url     : https://prove2.me/submissions/3a6c56c3-a5c4-4b29-bb4b-5222d07af5e8

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_1a.hex_5f.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_kLf
import Theorems.hex_91.hex_cc.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_ent3
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.ColumnLift
theorem _root_.solution {L : LevelData A r} {st : Start A} {n : ℕ} {Lf : ℕ → ℕ → A → Prop} (hst : IsLevelStart L st)
    (hS : LiftSys L st n Lf) (hn : r + 1 ≤ n) {E s V W u f t aa z2 : A} {X M : SlopeTestRemainingChoices S A} (hX : X = io E)
    (hs : ∀ Y, Commute (st.x Y) s) (hV : ∀ Y, Commute (st.x Y) V) (hW : ∀ Y, Commute (st.x Y) W)
    (hf : ∀ Y, Commute (st.x Y) f) (ht : ∀ Y, Commute (st.x Y) t)
    (hu : s * (E * V + W) = u) (hLu : Lf n (3 * (r + 1) * n) u) (ha : s * f * V = aa)
    (hLa : Lf n (8 * (r + 1) * n) aa) (hz : s * f * t * V = z2 * aa) (hLz : Lf 0 r z2)
    (hM : M - X ∈ dSpan st X (io f) (io t)) (e e' : Ix S) :
    Lf n (9 * (r + 1) * n) ((io s * (M * io V + io W) : SlopeTestRemainingChoices S A) e e') := by
  subst hX
  have comK : ∀ c : A, (∀ Y, Commute (st.x Y) c) → ∀ a ∈ kAlg st, Commute a c := by
    intro c hc a ha
    unfold kAlg at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨Y, _, rfl⟩ | ⟨Y, hYi, _, rfl⟩
      · exact hc Y
      · obtain ⟨h1, h2⟩ := hst.x_xi Y hYi
        show st.xi Y * c = c * st.xi Y
        calc st.xi Y * c = st.xi Y * c * (st.x Y * st.xi Y) := by rw [h1, mul_one]
          _ = st.xi Y * (c * st.x Y) * st.xi Y := by simp only [mul_assoc]
          _ = st.xi Y * (st.x Y * c) * st.xi Y := by rw [← (hc Y).eq]
          _ = st.xi Y * st.x Y * c * st.xi Y := by simp only [mul_assoc]
          _ = c * st.xi Y := by rw [h2, one_mul]
    | algebraMap z => exact Algebra.commutes z c
    | add x y _ _ hx hy => exact hx.add_left hy
    | mul x y _ _ hx hy => exact hx.mul_left hy
  have hcomm : ∀ (c : A) (N : SlopeTestRemainingChoices S A), (∀ i j, Commute c (N i j)) → io c * N = N * io c := by
    intro c N h
    ext i j
    simp only [io, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (h i j).eq
  have h39 : 3 * (r + 1) * n ≤ 9 * (r + 1) * n := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    norm_num
  have h79 : 7 * (r + 1) * n ≤ 9 * (r + 1) * n := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    norm_num
  have h89 : 8 * (r + 1) * n ≤ 9 * (r + 1) * n := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    norm_num
  have hr9 : r + 8 * (r + 1) * n ≤ 9 * (r + 1) * n := by nlinarith [hn]
  have key : ∀ D : SlopeTestRemainingChoices S A, D ∈ dSpan st (io E : SlopeTestRemainingChoices S A) (io f) (io t) → ∀ e e', Lf n (9 * (r + 1) * n) (s * D e e' * V) := by
    intro D hD
    unfold dSpan at hD
    induction hD using Submodule.span_induction with
    | mem D hD =>
      rcases hD with ⟨α, β, γ, hα, hβ, hγ, rfl⟩ | ⟨γ, hγ, rfl | rfl⟩
      · intro e e'
        have cs : ∀ N : SlopeTestRemainingChoices S A, kMat st N → io s * N = N * io s :=
          fun N hN => hcomm s N (fun i j => (comK s hs _ (hN i j)).symm)
        have cV : ∀ N : SlopeTestRemainingChoices S A, kMat st N → io V * N = N * io V :=
          fun N hN => hcomm V N (fun i j => (comK V hV _ (hN i j)).symm)
        have hsW : ∀ Y, Commute (st.x Y) (s * W) := fun Y => (hs Y).mul_right (hW Y)
        have cSW : io (s * W) * β = β * io (s * W) := hcomm _ β (fun i j => (comK _ hsW _ (hβ i j)).symm)
        have hsEV : s * E * V = u - s * W := by rw [← hu]; simp only [mul_add, mul_assoc]; abel
        have e3 : io s * (io E * β - β * io E) * io V = io u * β - β * io u := by
          have e2 : io s * (io E * β - β * io E) * io V =
              io s * io E * (β * io V) - io s * β * io E * io V := by simp only [mul_sub, sub_mul, mul_assoc]
          rw [e2, ← cV β hβ, cs β hβ]
          have e4 : io s * io E * (io V * β) - β * io s * io E * io V =
              io (s * E * V) * β - β * io (s * E * V) := by
            simp only [io, map_mul, mul_assoc]
          rw [e4, hsEV]
          have e5 : io (u - s * W) * β - β * io (u - s * W) =
              io u * β - β * io u - (io (s * W) * β - β * io (s * W)) := by
            simp only [io, map_sub, sub_mul, mul_sub]; abel
          rw [e5, cSW, sub_self, sub_zero]
        have e6 : io s * (α * (io E * β - β * io E) * γ) * io V = α * (io u * β - β * io u) * γ := by
          calc io s * (α * (io E * β - β * io E) * γ) * io V
              = io s * α * (io E * β - β * io E) * (γ * io V) := by simp only [mul_assoc]
            _ = α * io s * (io E * β - β * io E) * (io V * γ) := by rw [cs α hα, ← cV γ hγ]
            _ = α * (io s * (io E * β - β * io E) * io V) * γ := by simp only [mul_assoc]
            _ = α * (io u * β - β * io u) * γ := by rw [e3]
        have e7 : s * (α * (io E * β - β * io E) * γ : SlopeTestRemainingChoices S A) e e' * V =
            (io s * (α * (io E * β - β * io E) * γ) * io V : SlopeTestRemainingChoices S A) e e' := by
          simp [io, mul_assoc]
        rw [e7, e6]
        exact hS.mono le_rfl h79 (ent3 hS hα hβ hγ hLu e e')
      · intro e e'
        have c1 : Commute (γ e e') s := comK s hs _ (hγ e e')
        have c2 : Commute (γ e e') f := comK f hf _ (hγ e e')
        have eq : s * (io f * γ : SlopeTestRemainingChoices S A) e e' * V = γ e e' * aa := by
          rw [← ha]
          simp only [io, Matrix.scalar_apply, Matrix.diagonal_mul]
          calc s * (f * γ e e') * V = s * (γ e e' * f) * V := by rw [← c2.eq]
            _ = s * γ e e' * f * V := by simp only [mul_assoc]
            _ = γ e e' * s * f * V := by rw [← c1.eq]
            _ = γ e e' * (s * f * V) := by simp only [mul_assoc]
        rw [eq]
        exact hS.mono (le_of_eq (by ring)) (le_trans (le_of_eq (by ring)) h89)
          (hS.mul (kLf hS (hγ e e')) hLa)
      · intro e e'
        have c1 : Commute (γ e e') s := comK s hs _ (hγ e e')
        have c2 : Commute (γ e e') f := comK f hf _ (hγ e e')
        have c4 : Commute (γ e e') t := comK t ht _ (hγ e e')
        have eq : s * (io f * io t * γ : SlopeTestRemainingChoices S A) e e' * V = γ e e' * z2 * aa := by
          rw [mul_assoc (γ e e'), ← hz]
          simp only [io, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
          calc s * (f * t * γ e e') * V = s * f * (t * γ e e') * V := by simp only [mul_assoc]
            _ = s * f * (γ e e' * t) * V := by rw [← c4.eq]
            _ = s * (f * γ e e') * t * V := by simp only [mul_assoc]
            _ = s * (γ e e' * f) * t * V := by rw [← c2.eq]
            _ = s * γ e e' * f * t * V := by simp only [mul_assoc]
            _ = γ e e' * s * f * t * V := by rw [← c1.eq]
            _ = γ e e' * (s * f * t * V) := by simp only [mul_assoc]
        rw [eq]
        exact hS.mono (le_of_eq (by ring)) (le_trans (le_of_eq (by ring)) hr9)
          (hS.mul (hS.mul (kLf hS (hγ e e')) hLz) hLa)
    | zero => intro e e'; simpa using hS.zero n (9 * (r + 1) * n)
    | add x y _ _ hx hy => intro e e'; simpa [mul_add, add_mul] using hS.add (hx e e') (hy e e')
    | smul a x _ hx => intro e e'; simpa using hS.smul a (hx e e')
  have eM : (io s * (M * io V + io W) : SlopeTestRemainingChoices S A) e e' = (if e = e' then u else 0) + s * (M - io E : SlopeTestRemainingChoices S A) e e' * V := by
    simp only [io, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rw [← hu]; simp only [mul_add, mul_sub, sub_mul, mul_assoc]; abel
    · simp [mul_assoc]
  rw [eM]
  refine hS.add ?_ (key (M - io E) hM e e')
  split_ifs
  · exact hS.mono le_rfl h39 hLu
  · exact hS.zero _ _
end Formalism.FourierDecayAlt.P.TLA.ColumnLift
