-- Prove2me | solution 1 for GroundTheory.Automorphic.isIrreducible_subquotientRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:31.220939+00:00
-- url     : https://prove2.me/submissions/421a0ddd-e5b7-40ee-be1e-e9d4bc8405a1

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}
namespace GroundTheory.Automorphic
theorem _root_.solution {A B : Subrepresentation ρ} (h : A ⋖ B) :
    (subquotientRep A B).IsIrreducible := by
  set T := A.toSubmodule.comap B.toSubmodule.subtype
  obtain ⟨b₀, hb₀B, hb₀A⟩ := SetLike.exists_of_lt h.lt
  have hmk : ∀ b : B.toSubmodule, Submodule.Quotient.mk (p := T) b = 0 ↔ (b : V) ∈ A :=
    fun b => Submodule.Quotient.mk_eq_zero _
  refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => ?_⟩, eq_bot_or_eq_top := fun Z => ?_ }
  · have : Submodule.Quotient.mk (p := T) ⟨b₀, hb₀B⟩ ∈ (⊥ : Subrepresentation (subquotientRep A B)) := by
      rw [hbt]; trivial
    exact hb₀A ((hmk _).1 ((Submodule.mem_bot ℂ).1 this))

  let Z' : Subrepresentation ρ :=
    ⟨(Z.toSubmodule.comap T.mkQ).map B.toSubmodule.subtype, by
      rintro g _ ⟨b, hb, rfl⟩
      exact ⟨B.toRepresentation g b, Z.apply_mem_toSubmodule g hb, rfl⟩⟩
  have hAZ : A ≤ Z' := fun a ha => ⟨⟨a, h.le ha⟩, by
    show Submodule.Quotient.mk (p := T) _ ∈ Z.toSubmodule
    rw [(hmk _).2 ha]
    exact Z.toSubmodule.zero_mem, rfl⟩
  have hZB : Z' ≤ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  have hmem : ∀ b : B.toSubmodule, (b : V) ∈ Z' → Submodule.Quotient.mk (p := T) b ∈ Z := by
    rintro b ⟨b', hb', hbb'⟩
    rw [show b = b' from Subtype.ext hbb'.symm]
    exact hb'
  rcases h.eq_or_eq hAZ hZB with hZ | hZ
  · left
    refine Subrepresentation.toSubmodule_injective (eq_bot_iff.2 fun q hq => ?_)
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective T q
    have : (b : V) ∈ Z' := ⟨b, hq, rfl⟩
    rw [hZ] at this
    exact (Submodule.mem_bot ℂ).2 ((hmk b).2 this)
  · right
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun q _ => ?_)
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective T q
    exact hmem b (by rw [hZ]; exact b.2)
end GroundTheory.Automorphic
