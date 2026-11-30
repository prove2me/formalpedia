-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisLines.algebraMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:06.194691+00:00
-- url     : https://prove2.me/submissions/f161ac62-d3ef-4404-bb0f-9159694d953d

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLines
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisLines
theorem _root_.solution : Function.Injective (algebraMap k 𝔸[k]) := by
  intro x y h
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace k))
  have h1 := congrArg (fun a : 𝔸[k] =>
    (Prod.fst (show InfiniteAdeleRing k × IsDedekindDomain.FiniteAdeleRing (𝓞 k) k from a)) v) h
  exact (algebraMap k v.Completion).injective h1
end GlobalTheory.CompanionTheory.RgEisLines
