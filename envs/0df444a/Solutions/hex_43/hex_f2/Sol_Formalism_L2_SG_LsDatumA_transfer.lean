-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:21.855341+00:00
-- url     : https://prove2.me/submissions/fdc95728-5b7e-499b-8ecb-6a849401adeb

import Mathlib
import Definitions.hex_b2.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GramMMUnitOfTerm
import Definitions.hex_92.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmulCancelQ
import Theorems.hex_b0.hex_00.Thm_Formalism_L2_SG_LsDatumA_dec_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (t₁ t₂ : Term V M r) (ψ : ↥(H.W0 t₁.f t₁.f') ≃ₗ[E] ↥(H.W0 t₂.f t₂.f'))
    (hU₂ : IsCompl (Submodule.span E (Set.range (Sum.elim t₂.f t₂.f'))) (H.W0 t₂.f t₂.f'))
    (g₁ g₂ : Fin (r + 1) → V)
    (hY₂ : H.X g₂ ≤ Submodule.span E (Set.range (Sum.elim t₂.f t₂.f')))
    (hW₁ : H.W0 t₁.f t₁.f' ≤ H.perp (H.X g₁)) (hW₂ : H.W0 t₂.f t₂.f' ≤ H.perp (H.X g₂))
    (χ : H.Wb g₁ ≃ₗ[E] H.Wb g₂)
    (hC1 : ∀ w : ↥(H.W0 t₁.f t₁.f'), χ (H.mkW g₁ ⟨w, hW₁ w.2⟩) = H.mkW g₂ ⟨ψ w, hW₂ (ψ w).2⟩)
    (hC2 : ∀ u ∈ Submodule.span E (Set.range (Sum.elim t₁.f t₁.f')), ∀ hu : u ∈ H.perp (H.X g₁),
      ∃ u' ∈ Submodule.span E (Set.range (Sum.elim t₂.f t₂.f')), ∃ hu' : u' ∈ H.perp (H.X g₂),
        χ (H.mkW g₁ ⟨u, hu⟩) = H.mkW g₂ ⟨u', hu'⟩)
    {u₁ : V} (hu₁U : u₁ ∈ Submodule.span E (Set.range (Sum.elim t₁.f t₁.f'))) (hu₁p : u₁ ∈ H.perp (H.X g₁))
    (n : ↥(H.W0 t₁.f t₁.f')) (hx₁ : u₁ + n ∈ H.perp (H.X g₁))
    {a b : V} (ha : a ∈ Submodule.span E (Set.range (Sum.elim t₂.f t₂.f'))) (hb : b ∈ H.W0 t₂.f t₂.f')
    (hap : a ∈ H.perp (H.X g₂)) (hx₂ : a + b ∈ H.perp (H.X g₂))
    (h : χ (H.mkW g₁ ⟨u₁ + n, hx₁⟩) = H.mkW g₂ ⟨a + b, hx₂⟩) :
    b = ψ n ∧ χ (H.mkW g₁ ⟨u₁, hu₁p⟩) = H.mkW g₂ ⟨a, hap⟩ := by
  obtain ⟨u', hu'U, hu'p, hχu⟩ := hC2 u₁ hu₁U hu₁p
  have hsplit : (⟨u₁ + n, hx₁⟩ : H.perp (H.X g₁)) = ⟨u₁, hu₁p⟩ + ⟨(n : V), hW₁ n.2⟩ := rfl
  rw [hsplit, map_add, map_add, hχu, hC1, ← map_add] at h
  unfold HermSp.mkW at h
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  have hz : u' + (ψ n : V) - (a + b) ∈ H.X g₂ := h
  have hzU := hY₂ hz
  have e : (u' - a - (u' + (ψ n : V) - (a + b))) + ((ψ n : V) - b) = 0 + 0 := by abel
  have key := dec_unique hU₂
    (Submodule.sub_mem _ (Submodule.sub_mem _ hu'U ha) hzU) (Submodule.zero_mem _)
    (Submodule.sub_mem _ (ψ n).2 hb) (Submodule.zero_mem _) e
  have hbψ : b = ψ n := (sub_eq_zero.mp key.2).symm
  refine ⟨hbψ, ?_⟩
  rw [hχu]
  unfold HermSp.mkW
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  show u' - a ∈ H.X g₂
  have : u' - a = u' + (ψ n : V) - (a + b) := by rw [hbψ]; abel
  rw [this]
  exact hz
end Formalism.L2.SG.LsDatumA
