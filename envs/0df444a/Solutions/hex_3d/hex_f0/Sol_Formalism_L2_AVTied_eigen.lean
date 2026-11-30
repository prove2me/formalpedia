-- Prove2me | solution 1 for Formalism.L2.AVTied.eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:57:07.979047+00:00
-- url     : https://prove2.me/submissions/a08f55ad-6ca2-46c7-a43c-a990e88f557f

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
namespace Formalism.L2
namespace AVTied
theorem _root_.solution {D : D7} {M : MtFam D} (A : AVTied D M) (i : D.nd.Loc) (P : D.naut.AV i) (x : D.nd.X i)
    (hx : D.naut.ptV i P = some x) (w : PlE D.host) (k : ℕ) (s : ReciprocityTheory.Aut.SplitPlace D.host.E)
    (ϖ : s.v.adicCompletion (NumberField.maximalRealSubfield D.host.E)) (hw : SplitOut D.nd i w)
    (hc : IsConjPl D.host w s.w) (hu : Formalism.AUTREP.IsUnif D.host.E s.v ϖ) (k1 : 1 ≤ k) (k2 : k ≤ D.R.nV)
    (y : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) (hy : y ∈ D.naut.typeV i P) :
    NG.tN (M.loc i).J s ϖ k ((M.loc i).real y) =
      iotaOC D i ((D.nd.hT i w k : D.nd.X i → D.nd.O i) x) • (M.loc i).real y :=
  (A.ptV i P x).1 hx w k s ϖ hw hc hu k1 k2 y hy
end AVTied
end Formalism.L2
