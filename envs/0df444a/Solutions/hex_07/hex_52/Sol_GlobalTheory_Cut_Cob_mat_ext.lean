-- Prove2me | solution 1 for GlobalTheory.Cut.Cob.mat_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:49:01.992237+00:00
-- url     : https://prove2.me/submissions/3c93bc5e-82b1-48ae-be96-be3377b5e76b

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
variable {D : D7} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
  {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i} {S : IdempotentChoiceData D.nd i}
namespace GlobalTheory.Cut.Cob
theorem _root_.solution {k : ℕ} {A B : Matrix (Fin k) (Fin k) (D.nd.O i)}
    (h : ∀ v, (A.map (toK D.nd i)).mulVec v = (B.map (toK D.nd i)).mulVec v) : A = B := by
  apply Matrix.map_injective (IsFractionRing.injective (D.nd.O i) (KK D.nd i))
  exact Matrix.mulVec_injective (funext h)
end GlobalTheory.Cut.Cob
