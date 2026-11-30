-- Prove2me | solution 1 for GlobalTheory.Cut.Cob.inSpan_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:26.928054+00:00
-- url     : https://prove2.me/submissions/7238d48e-bd48-4377-af5a-7c0f84af3a9b

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob
variable {D : D7} {i : D.nd.Loc} {X' : Type} {T' : Subalgebra (D.nd.O i) (X' → D.nd.O i)}
  {rep : X' → (GE D.nd →* MatN D.nd i)}
namespace GlobalTheory.Cut.Cob
theorem _root_.solution {ι : Type} [Fintype ι] (f : ι → X' → D.nd.O i) (g : ι → GE D.nd) (hf : ∀ k, f k ∈ T') :
    InSpan D.nd i T' rep (∑ k, fun x' => f k x' • rep x' (g k)) :=
  ⟨Fintype.card ι, fun k => f ((Fintype.equivFin ι).symm k), fun k => g ((Fintype.equivFin ι).symm k),
    fun _ => hf _, (Equiv.sum_comp (Fintype.equivFin ι).symm fun k => fun x' => f k x' • rep x' (g k)).symm⟩
end GlobalTheory.Cut.Cob
