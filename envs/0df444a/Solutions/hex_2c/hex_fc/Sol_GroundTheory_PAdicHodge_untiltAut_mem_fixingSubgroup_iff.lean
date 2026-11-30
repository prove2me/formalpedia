-- Prove2me | solution 1 for GroundTheory.PAdicHodge.untiltAut_mem_fixingSubgroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:06.69027+00:00
-- url     : https://prove2.me/submissions/b3a95d48-2bd3-4b62-9e14-26d389236296

import Mathlib
import Definitions.hex_5c.hex_c9.Def_GroundTheory_PAdicHodge_TiltEquiv
import Definitions.hex_9c.hex_4e.Def_GroundTheory_PAdicHodge_FWNatural
import Theorems.hex_e0.hex_ab.Thm_GroundTheory_PAdicHodge_untiltAut_apply_of_le
import Theorems.hex_f5.hex_ab.Thm_GroundTheory_PAdicHodge_finiteDimensional_of_le_tilt
import Theorems.hex_91.hex_40.Thm_GroundTheory_PAdicHodge_finrank_untiltField
import Theorems.hex_d0.hex_3a.Thm_GroundTheory_PAdicHodge_untiltAutHom_bijective
import Theorems.hex_70.hex_2f.Thm_GroundTheory_PAdicHodge_untiltField_mono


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
open GroundTheory GroundTheory.PAdicHodge
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "𝒪C♭" => PreTilt (normInteger C) p
local notation "θ" => WittVector.fontaineTheta (normInteger C) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (N : IntermediateField K♭ C♭) [FiniteDimensional K♭ N]
    [IsGalois K♭ N] {M : IntermediateField K♭ C♭} (h : M ≤ N) (σ : N ≃ₐ[K♭] N) :
    untiltAut N σ ∈ (IntermediateField.restrict (untiltField_mono (K := K) (p := p) h)).fixingSubgroup ↔
      σ ∈ (IntermediateField.restrict h).fixingSubgroup := by
  classical
  have hMfin : FiniteDimensional K♭ M := finiteDimensional_of_le_tilt h
  obtain ⟨hbij, hgal⟩ := untiltAutHom_bijective (K := K) (C := C) (p := p) N
  set M' := IntermediateField.restrict h
  set L' := IntermediateField.restrict (untiltField_mono (K := K) (p := p) h)
  have hJH : ∀ τ ∈ M'.fixingSubgroup, untiltAut N τ ∈ L'.fixingSubgroup := by
    intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
    intro x hx
    have hx' : (x : C) ∈ untiltField K C p M := (IntermediateField.mem_restrict _ x).1 hx
    exact untiltAut_apply_of_le h τ
      (fun y hy => hτ y ((IntermediateField.mem_restrict h y).2 hy)) ⟨x, hx'⟩
  refine ⟨fun hσ => ?_, hJH σ⟩

  have hM'fin : Module.finrank K♭ M' = Module.finrank K♭ M :=
    (IntermediateField.restrictAlgEquiv h).toLinearEquiv.finrank_eq.symm
  have hL'fin : Module.finrank K L' = Module.finrank K (untiltField K C p M) :=
    (IntermediateField.restrictAlgEquiv (untiltField_mono (K := K) (p := p) h)).toLinearEquiv.finrank_eq.symm
  have h1 : Module.finrank K♭ M' * Module.finrank M' N = Module.finrank K♭ N :=
    Module.finrank_mul_finrank K♭ M' N
  have h2 : Module.finrank K L' * Module.finrank L' (untiltField K C p N) =
      Module.finrank K (untiltField K C p N) :=
    Module.finrank_mul_finrank K L' (untiltField K C p N)
  rw [finrank_untiltField, hL'fin, finrank_untiltField, ← hM'fin, ← h1] at h2
  have hpos : 0 < Module.finrank K♭ M' := Module.finrank_pos
  have hdeg : Module.finrank L' (untiltField K C p N) = Module.finrank M' N :=
    Nat.eq_of_mul_eq_mul_left hpos h2
  have hcard : Nat.card L'.fixingSubgroup ≤ Nat.card M'.fixingSubgroup := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, IsGalois.card_fixingSubgroup_eq_finrank, hdeg]
  set φ : M'.fixingSubgroup → L'.fixingSubgroup := fun τ => ⟨untiltAut N τ, hJH τ τ.2⟩
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (hbij.1 (congrArg Subtype.val hab :))
  obtain ⟨τ, hτ⟩ := (hφ.bijective_of_nat_card_le hcard).2 ⟨untiltAut N σ, hσ⟩
  have : (τ : N ≃ₐ[K♭] N) = σ := hbij.1 (congrArg Subtype.val hτ :)
  exact this ▸ τ.2
end GroundTheory.PAdicHodge
