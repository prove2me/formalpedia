-- Prove2me | Definitions.hex_cf.hex_31.Def_Formalism_LocalToGlobal_SelSideN
-- name    : Formalism_LocalToGlobal_SelSideN
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:33:39.0268+00:00
-- url     : https://prove2.me/theorems/cf31b9d4-fb1c-5ba1-bae3-fba8a9b1fd01
-- title:
--   Sel Side N
-- statement:
--   Definitions and structural lemmas for Sel Side N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SelSideN.lean

import Definitions.hex_20.hex_33.Def_Formalism_LocalToGlobal_SelSide
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
namespace Formalism.L2
section
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
def PqN (R : RecT ex)
    (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → HeightOneSpectrum (𝓞 D.host.E)) : Prop :=
  ∀ (i : D.ntw.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host)) (ψ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (D.ntw.Ok i k)ˣ)
    (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hadm : NX.AdmTw D i k Q ψ),
    Formalism.MainNotions.LatticeVariant.ConjCl (D := D) Q →
    (R.T.n.exp.mtV i j b k Q ψ h1 h2 hadm).QP = Formalism.IndefR.NX.qpOf D Pq Q ∧
      (R.T.n.exp.mtV i j b k Q ψ h1 h2 hadm).DP = Formalism.IndefR.NX.qpOf D Pq (D.ntw.pD i)
def SelSideN (R : RecT ex)
    (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → HeightOneSpectrum (𝓞 D.host.E)) : Prop :=
  SelSidePq R Pq ∧ PqN R Pq
end
end Formalism.L2


