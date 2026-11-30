-- Prove2me | Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:26:56.99252+00:00
-- url     : https://prove2.me/theorems/6dff8995-3521-593e-81fc-b8ddec0f0822
-- title:
--   Algebra Smul Comm Class Complex
-- statement:
--   Definitions and structural lemmas for Algebra Smul Comm Class Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qe25.OmX :
    (m : ℕ) → Set (Fin m → ℂ) :=
    fun (m : ℕ) ↦ {x : Fin m → ℂ | ∀ (l : Fin m), x l ≠ (0 : ℂ)}
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qe25.Mx :
    ℕ → ℕ → Type :=
    fun (k r : ℕ) ↦ Matrix (Fin ((2 : ℕ) * r + k + (1 : ℕ))) (Fin ((2 : ℕ) * r + k + (1 : ℕ))) ℂ
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qe25.Fn.{u_2} :
    ℕ → ℕ → Type u_2 → Type u_2 :=
    fun (k r : ℕ) (E : Type u_2) ↦ (Fin r → ℂ) → UpperTheory.Reformulated.B.Qe25.Mx k r → E
noncomputable def UpperTheory.Reformulated.B.Qe25.Mdim :
    ℕ → (r : ℕ) → Fin r → ℕ :=
    fun (k r : ℕ) (a : Fin r) ↦ (2 : ℕ) * (r - (↑a : ℕ)) + k + (1 : ℕ)
theorem UpperTheory.Reformulated.B.Qe25.aux5 :
    ∀ (k r : ℕ) (a : Fin r), (2 : ℕ) * r + k - (↑a : ℕ) < (2 : ℕ) * r + k + (1 : ℕ) := by
  intro k r a
  omega
noncomputable def UpperTheory.Reformulated.B.Qe25.esI :
    (k r : ℕ) → Fin r → Fin ((2 : ℕ) * r + k + (1 : ℕ)) :=
    fun (k r : ℕ) (a : Fin r) ↦
      (⟨(2 : ℕ) * r + k - (↑a : ℕ), UpperTheory.Reformulated.B.Qe25.aux5 k r a⟩ : Fin ((2 : ℕ) * r + k + (1 : ℕ)))
theorem UpperTheory.Reformulated.B.Qe25.aux7 :
    ∀ (k r : ℕ) (a : Fin r), (↑a : ℕ) < (2 : ℕ) * r + k + (1 : ℕ) := by
  intro k r a
  have := a.isLt
  omega
noncomputable def UpperTheory.Reformulated.B.Qe25.eI :
    (k r : ℕ) → Fin r → Fin ((2 : ℕ) * r + k + (1 : ℕ)) :=
    fun (k r : ℕ) (a : Fin r) ↦ (⟨(↑a : ℕ), UpperTheory.Reformulated.B.Qe25.aux7 k r a⟩ : Fin ((2 : ℕ) * r + k + (1 : ℕ)))
noncomputable def UpperTheory.Reformulated.B.Qe25.w1 :
    (k r : ℕ) → Fin r → ℂ → UpperTheory.Reformulated.B.Qe25.Mx k r :=
    fun (k r : ℕ) (l : Fin r) (c : ℂ) (p q : Fin ((2 : ℕ) * r + k + (1 : ℕ))) ↦
      if p = UpperTheory.Reformulated.B.Qe25.esI k r l ∧ q = UpperTheory.Reformulated.B.Qe25.eI k r l then c
      else
        if p = UpperTheory.Reformulated.B.Qe25.eI k r l ∧ q = UpperTheory.Reformulated.B.Qe25.esI k r l then (Star.star c)⁻¹
        else if p = q ∧ p ≠ UpperTheory.Reformulated.B.Qe25.eI k r l ∧ p ≠ UpperTheory.Reformulated.B.Qe25.esI k r l then (1 : ℂ) else (0 : ℂ)
noncomputable def UpperTheory.Reformulated.B.Qe25.wCell :
    (k r : ℕ) → Fin (r + (1 : ℕ)) → (Fin r → ℂ) → UpperTheory.Reformulated.B.Qe25.Mx k r :=
    fun (k r : ℕ) (i : Fin (r + (1 : ℕ))) (c : Fin r → ℂ) ↦
      (List.map (fun (a : Fin r) ↦ UpperTheory.Reformulated.B.Qe25.w1 k r a (c a))
          (List.filter (fun (a : Fin r) ↦ Decidable.decide ((↑a : ℕ) < (↑i : ℕ))) (List.finRange r))).prod
noncomputable def UpperTheory.Reformulated.B.Qe25.resG.{u_1} :
    {E : Type u_1} →
      [inst : NormedAddCommGroup E] →
        [NormedSpace ℂ E] → (k r : ℕ) → Fin (r + (1 : ℕ)) → (UpperTheory.Reformulated.B.Qe25.Mx k r → E) → UpperTheory.Reformulated.B.Qe25.Fn k r E :=
    fun {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] (k r : ℕ) (i : Fin (r + (1 : ℕ)))
        (J : UpperTheory.Reformulated.B.Qe25.Mx k r → E) (c : Fin r → ℂ) (g : UpperTheory.Reformulated.B.Qe25.Mx k r) ↦
      (↑(∏ a : Fin r, if (↑a : ℕ) < (↑i : ℕ) then ‖c a‖ ^ (UpperTheory.Reformulated.B.Qe25.Mdim k r a - (1 : ℕ)) else (1 : ℝ)) : ℂ) •
        J (UpperTheory.Reformulated.B.Qe25.wCell k r i c * g)
noncomputable def UpperTheory.Reformulated.B.Qe25.gaugeF :
    ℕ → (r : ℕ) → (Fin r → ℂ) → ℂ :=
    fun (k r : ℕ) (c : Fin r → ℂ) ↦
      UpperTheory.Reformulated.B.Qe25.resG k r (Fin.last r) (fun (x : UpperTheory.Reformulated.B.Qe25.Mx k r) ↦ (1 : ℂ)) c (1 : UpperTheory.Reformulated.B.Qe25.Mx k r)
private theorem UpperTheory.Reformulated.B.Qe25.algebra_smulCommClass_complex.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {f g : (Fin m → ℂ) → E},
      f ∈
          {f : (Fin m → ℂ) → E |
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
        g ∈
            {f : (Fin m → ℂ) → E |
              ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f + g) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧
            ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (f + g) x = (0 : E) := by
  intro m E _ _ f g hf hg
  exact ⟨hf.1.add hg.1, fun x hx ↦ by simp [hf.2 x hx, hg.2 x hx]⟩
#print axioms UpperTheory.Reformulated.B.Qe25.algebra_smulCommClass_complex

private theorem UpperTheory.Reformulated.B.Qe25.zero_contDiffOn_supported.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E],
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (0 : (Fin m → ℂ) → E) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧
        ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (0 : (Fin m → ℂ) → E) x = (0 : E) := by
  intro m E _ _
  exact ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
#print axioms UpperTheory.Reformulated.B.Qe25.zero_contDiffOn_supported

private theorem UpperTheory.Reformulated.B.Qe25.sign_action_map_comm.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] (a : ℂ) {f : (Fin m → ℂ) → E},
      f ∈
          {f : (Fin m → ℂ) → E |
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a • f) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (a • f) x = (0 : E) := by
  intro m E _ _ a f hf
  exact ⟨hf.1.const_smul a, fun x hx ↦ by simp [hf.2 x hx]⟩
#print axioms UpperTheory.Reformulated.B.Qe25.sign_action_map_comm

noncomputable def UpperTheory.Reformulated.B.Qe25.WSm.{u_1} :
    (m : ℕ) → (E : Type u_1) → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℂ E] → Submodule ℂ ((Fin m → ℂ) → E) :=
    fun (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] ↦
      {
        carrier :=
          {f : (Fin m → ℂ) → E |
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)},
        add_mem' := @UpperTheory.Reformulated.B.Qe25.algebra_smulCommClass_complex m E inst inst_1, zero_mem' := UpperTheory.Reformulated.B.Qe25.zero_contDiffOn_supported m E,
        smul_mem' := UpperTheory.Reformulated.B.Qe25.sign_action_map_comm m E : Submodule ℂ ((Fin m → ℂ) → E) }


