-- Prove2me | Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:17:10.172057+00:00
-- url     : https://prove2.me/theorems/946de698-3893-4cbb-9707-44110e4f7a22
-- title:
--   PStep Two Piece
-- statement:
--   Definitions and structural lemmas for PStep Two Piece, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Theorems.hex_64.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twistSys_sub_mul_ed3d7223ab6a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
namespace StepTwo.Piece
section CechIso
variable {n : ℕ} {U : Finset (Fin n)} {R : Type*} [CommRing R]
end CechIso
section Chart
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
theorem twist_sub_def {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E]
    (F : SubSystem S x E) (Q : SubSystem S x Ω) (I : Chart x) :
    (F.twist Q).sub I = Submodule.span (chartRing S x I) {z | ∃ q ∈ Q.sub I, ∃ y ∈ F.sub I, z = q • y} :=
  rfl
theorem zpow_mem_twistMod (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) (k : ℤ) :
    x i ^ k ∈ twistMod S x k I := by
  rw [twistMod_eq_span k I hi]
  exact Submodule.mem_span_singleton_self _
theorem mul_mem_twist_twistSys (Q : SubSystem S x Ω) (I : Chart x) {k m : ℤ} {z o : Ω}
    (hz : z ∈ (Q.twist (twistSys S x k)).sub I) (ho : o ∈ twistMod S x m I) :
    z * o ∈ (Q.twist (twistSys S x (k + m))).sub I := by
  rw [SubSystem.twist_sub_eq_mul_of_line] at hz ⊢
  rw [← twistSys_sub_mul k m I]
  have h : z * o ∈ ((twistSys S x k).sub I * Q.sub I) * (twistSys S x m).sub I :=
    Submodule.mul_mem_mul hz ho
  rwa [mul_assoc, mul_comm (Q.sub I), ← mul_assoc] at h
end Chart
section Tilde
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
omit [IsScalarTower S Ω E] in

theorem zpow_smul_mem_tilde (M : FinGradedSub (S := S) (x := x) E) (I : Chart x) {i : Fin (N + 1)}
    (hi : i ∈ I.1) {a : ℤ} {n : E} (hn : n ∈ M.piece a) : x i ^ (-a) • n ∈ M.tilde 0 I := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · refine Submodule.subset_span ⟨n, X i ^ k, k, k, pow_mem (X_mem_monos hi) k, isHomogeneous_X_pow i k, hn,
      sub_self _, ?_⟩
    rw [map_pow, aeval_X, zpow_neg, zpow_natCast]
  · have h1 := M.smul_mem k (-k) (X i ^ k) n (isHomogeneous_X_pow i k) hn
    rw [neg_add_cancel] at h1
    refine Submodule.subset_span ⟨aeval x (X i ^ k : Poly S N) • n, 1, 0, 0, one_mem _, isHomogeneous_one _ _,
      h1, by simp, ?_⟩
    rw [map_one, inv_one, one_smul, neg_neg, map_pow, aeval_X, zpow_natCast]
end Tilde
section Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} (pp : Ideal (Poly S N)) (Q : SubSystem S x Ω)
  (c : ℤ)
omit [IsScalarTower S Ω E] in

theorem smul_mem_of_mem (hg : g ∈ N₁.piece e) (I : Chart x) {q : Ω}
    (hq : q ∈ (Q.twist (twistSys S x (c - e))).sub I) :
    q • g ∈ ((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I := by
  obtain ⟨i, hi⟩ := I.2.1
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
  have h1 := mul_mem_twist_twistSys Q I hq (zpow_mem_twistMod I hi e)
  rw [sub_add_cancel] at h1
  refine Submodule.subset_span ⟨q * x i ^ e, h1, x i ^ (-e) • g, zpow_smul_mem_tilde N₁ I hi hg, ?_⟩
  rw [smul_smul, mul_assoc, ← zpow_add₀ hxi, add_neg_cancel, zpow_zero, mul_one]
omit [IsScalarTower S Ω E] in

theorem smul_mem_of_mem_ideal
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I : Chart x) {z : Ω} (hz : z ∈ ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)).sub I) :
    z • g ∈ ((N₀.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I := by
  obtain ⟨i, hi⟩ := I.2.1
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
  rw [twist_sub_def] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨α, hα, w, hw, rfl⟩ := hz
    have hw' := mul_mem_twist_twistSys Q I hw (zpow_mem_twistMod I hi e)
    rw [sub_add_cancel] at hw'
    change α ∈ idealMod pp I at hα
    unfold idealMod at hα
    induction hα using Submodule.span_induction with
    | mem α hα =>
      obtain ⟨f, s, d, hf, hs, hfd, hsd, rfl⟩ := hα
      have hs0 := eval_ne_zero_of_mem_monos I hs
      have hfg := (hiff f d hfd).mp hf
      have hu : x i ^ d / aeval x s ∈ chartRing S x I :=
        ⟨X i ^ d, s, d, hs, isHomogeneous_X_pow i d, hsd, by rw [map_pow, aeval_X]⟩
      refine Submodule.subset_span ⟨(x i ^ d / aeval x s) * (w * x i ^ e),
        (Q.twist (twistSys S x c)).sub I |>.smul_mem (⟨_, hu⟩ : chartRing S x I) hw',
        x i ^ (-(e + d)) • aeval x f • g, zpow_smul_mem_tilde N₀ I hi hfg, ?_⟩
      rw [smul_smul, smul_smul, smul_eq_mul]
      congr 1
      rw [zpow_neg, zpow_add₀ hxi, zpow_natCast]
      field_simp
    | zero => rw [zero_smul, zero_smul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_smul, add_smul]; exact add_mem ha hb
    | smul a α _ hα =>
      change (((a : Ω) * α) • w) • g ∈ _
      rw [smul_eq_mul, mul_assoc, mul_smul]
      exact Submodule.smul_mem _ a hα
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
  | smul a z _ hz =>
    change ((a : Ω) • z) • g ∈ _
    rw [smul_assoc]
    exact Submodule.smul_mem _ a hz
def approx (I : Chart x) (F : Submodule (chartRing S x I) Ω) (G₀ : Submodule (chartRing S x I) E) (g : E) :
    Submodule (chartRing S x I) E where
  carrier := {y | ∃ q ∈ F, y - q • g ∈ G₀}
  add_mem' := by
    rintro y y' ⟨q, hq, hy⟩ ⟨q', hq', hy'⟩
    refine ⟨q + q', add_mem hq hq', ?_⟩
    have h : y + y' - (q + q') • g = (y - q • g) + (y' - q' • g) := by rw [add_smul]; abel
    rw [h]
    exact add_mem hy hy'
  zero_mem' := ⟨0, zero_mem _, by rw [zero_smul, sub_zero]; exact zero_mem _⟩
  smul_mem' := by
    rintro a y ⟨q, hq, hy⟩
    refine ⟨a • q, F.smul_mem a hq, ?_⟩
    have h : a • y - (a • q) • g = a • (y - q • g) := by
      rw [smul_sub]
      congr 1
      change ((a : Ω) * q) • g = (a : Ω) • (q • g)
      rw [mul_smul]
    rw [h]
    exact G₀.smul_mem a hy
end Step
section Kernel
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E]
  (N₀ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x) (c : ℤ)
end Kernel
section Iso
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x)
  (c : ℤ)
def gMap (hg : g ∈ N₁.piece e) (I : Chart x) :
    (Q.twist (twistSys S x (c - e))).sub I →ₗ[S] ((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I where
  toFun q := ⟨(q : Ω) • g, smul_mem_of_mem N₁ Q.toSubSystem c hg I q.2⟩
  map_add' a b := Subtype.ext (add_smul (a : Ω) b g)
  map_smul' r a := Subtype.ext (smul_assoc r (a : Ω) g)
def gBar (hg : g ∈ N₁.piece e)
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I : Chart x) :
    ((Q.twist (twistSys S x (c - e))).sub I ⧸ SubSystem.quotSub (Q.twist (twistSys S x (c - e)))
      ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)) I) →ₗ[S]
    (((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I ⧸ SubSystem.quotSub
      ((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))) ((N₀.tildeSys 0).twist (Q.twist (twistSys S x c))) I) :=
  (SubSystem.quotSub _ _ I).mapQ (SubSystem.quotSub _ _ I) (gMap N₁ Q c hg I)
    (fun _ hy => smul_mem_of_mem_ideal N₀ pp Q.toSubSystem c hiff I hy)
end Iso
end StepTwo.Piece
end
end GroundTheory.Heights₂.Heights.Kleiman


