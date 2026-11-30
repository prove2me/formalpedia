-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.addChar_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:44.99531+00:00
-- url     : https://prove2.me/submissions/066146fb-be84-4b30-9585-72f1593c1ec5

import Mathlib
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {g : ℕ} [Fact g.Prime] {K : Type} [Field K] [Finite K] [Algebra (ZMod g) K]
    (ψ₀ : AddChar (ZMod g) Circle) (h₀ : ψ₀ ≠ 1) (ψb : AddChar K Circle) :
    ∃ β : K, ∀ x : K, ψb x = ψ₀ (Algebra.trace (ZMod g) K (β * x)) := by
  classical
  have := Fintype.ofFinite K
  let F : K → AddChar K Circle := fun β =>
    (ψ₀.compAddMonoidHom (Algebra.trace (ZMod g) K).toAddMonoidHom).mulShift β
  have hF : ∀ β x, F β x = ψ₀ (Algebra.trace (ZMod g) K (β * x)) := fun β x => rfl
  have hinj : Function.Injective F := by
    intro a b hab
    by_contra hne
    have hd : a - b ≠ 0 := sub_ne_zero.2 hne
    apply h₀
    ext c
    obtain ⟨y, rfl⟩ := Algebra.trace_surjective (ZMod g) K c
    have h1 := DFunLike.congr_fun hab ((a - b)⁻¹ * y)
    rw [hF, hF] at h1
    have h2 : y = a * ((a - b)⁻¹ * y) - b * ((a - b)⁻¹ * y) := by
      rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    rw [h2, map_sub, AddChar.map_sub_eq_div, h1, div_self', AddChar.one_apply]
  have hfin : Finite (AddChar K Circle) := Finite.of_equiv _ (AddChar.circleEquivComplex (α := K)).toEquiv.symm
  have hc : Nat.card K = Nat.card (AddChar K Circle) := by
    rw [Nat.card_congr (AddChar.circleEquivComplex (α := K)).toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, AddChar.card_eq]
  obtain ⟨β, hβ⟩ := ((Nat.bijective_iff_injective_and_card F).2 ⟨hinj, hc⟩).2 ψb
  exact ⟨β, fun x => by rw [← hβ, hF]⟩
end DiscreteGroups.sglob.DzType
