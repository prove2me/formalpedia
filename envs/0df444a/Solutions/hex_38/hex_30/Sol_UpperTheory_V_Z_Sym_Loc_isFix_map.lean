-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.isFix_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:23:43.098206+00:00
-- url     : https://prove2.me/submissions/e336db09-b54a-4adc-8e37-8f43736a585f

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {c : K} {d m d' m' : EL Δ τ} (ψ : Sp Δ τ ≃ₗ[O] Sp Δ τ) (h1 : ∀ x y, herm c m (ψ x) (ψ y) = herm c m' x y)
    (h2 : ∀ x, semi d (ψ x) = ψ (semi d' x)) {S : Set (Sp Δ τ)} (h : IsFix O c d' m' S) : IsFix O c d m (ψ '' S) := by
  classical
  refine ⟨?_, fun y => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := h.fg
    refine ⟨s.image ψ, ?_⟩
    rw [Finset.coe_image, ← LinearEquiv.coe_coe, Submodule.span_image, Submodule.map_coe]
  · obtain ⟨y, rfl⟩ := ψ.surjective y
    rw [ψ.injective.mem_set_image, h.dual, Set.forall_mem_image]
    simp only [h1]
  · rw [← Set.image_comp]
    conv_rhs => rw [← h.stab, ← Set.image_comp]
    exact congrArg (· '' S) (funext h2)
end UpperTheory.V.Z.Sym.Loc
