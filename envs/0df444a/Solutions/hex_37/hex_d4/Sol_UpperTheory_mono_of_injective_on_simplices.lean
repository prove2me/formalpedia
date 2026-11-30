-- Prove2me | solution 1 for UpperTheory.mono_of_injective_on_simplices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:59.635175+00:00
-- url     : https://prove2.me/submissions/0c50b1d3-42bc-4d4f-9bf8-96cef025e4ca

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow
namespace UpperTheory
theorem _root_.solution :
    ∀ {S S' : Spc} (f : S ⟶ S'), (∀ (k : ℕ) (T : Scheme.{0}), Function.Injective (fun x : Sx S k T => x.map f)) → Mono f := by
  intro S S' f hf
  have hm : ∀ n : SimplexCategoryᵒᵖ, Mono (f.app n) := by
    intro n
    have hm' : ∀ T : Schemeᵒᵖ, Mono ((f.app n).app T) := by
      intro T
      rw [mono_iff_injective]
      exact hf n.unop.len T.unop
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app f
end UpperTheory
