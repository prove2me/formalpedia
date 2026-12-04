-- Prove2me | solution 1 for GlobalTheory.StdFrames.not_mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:35.867849+00:00
-- url     : https://prove2.me/submissions/90b1df88-9f47-4c5b-9dd3-11890d4559c6

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}
namespace GlobalTheory.StdFrames
theorem _root_.solution {p q : ℕ} (h : p.Coprime q) {Q : Pl D.host.E} (hp : (p : 𝓞 D.host.E) ∈ Q.asIdeal) :
    (q : 𝓞 D.host.E) ∉ Q.asIdeal := fun hq => by
  have h1 : IsCoprime (p : 𝓞 D.host.E) (q : 𝓞 D.host.E) := Nat.Coprime.cast h
  obtain ⟨a, b, e⟩ := h1
  exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ add_mem (Q.asIdeal.mul_mem_left _ hp) (Q.asIdeal.mul_mem_left _ hq)))
end GlobalTheory.StdFrames
