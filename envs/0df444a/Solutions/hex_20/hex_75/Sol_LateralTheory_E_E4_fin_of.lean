-- Prove2me | solution 1 for LateralTheory.E.E4.fin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:21:24.318132+00:00
-- url     : https://prove2.me/submissions/4c85a130-ae49-4b5b-ac83-f4bc92804ae3

import Definitions.hex_bd.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEFour
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4
namespace LateralTheory.E.E4
theorem _root_.solution {A C D E : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E] (φ : A →+ C)
    (r : A →+ D) (ψ : E →+ C) [Finite D] [Finite E] (hk : Finite φ.ker) (h : ∀ a, r a = 0 → ∃ b, ψ b = φ a) : Finite A := by
  rw [AddMonoidHom.finite_iff_finite_ker_range r]
  refine ⟨?_, inferInstance⟩
  rw [AddMonoidHom.finite_iff_finite_ker_range (φ.comp r.ker.subtype)]
  constructor
  · exact Finite.of_injective (fun x : (φ.comp r.ker.subtype).ker => (⟨x.1.1, x.2⟩ : φ.ker))
      (fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : φ.ker => z.1) hxy)))
  · have : (Set.range ψ).Finite := Set.finite_range _
    refine Set.Finite.subset this ?_
    rintro _ ⟨a, rfl⟩
    exact h a.1 a.2
end LateralTheory.E.E4
