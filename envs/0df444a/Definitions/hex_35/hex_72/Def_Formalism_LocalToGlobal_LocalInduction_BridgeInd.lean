-- Prove2me | Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
-- name    : Formalism_LocalToGlobal_LocalInduction_BridgeInd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:27:26.848688+00:00
-- url     : https://prove2.me/theorems/35726b30-051d-561b-8a95-f9ca63249584
-- title:
--   Bridge Ind
-- statement:
--   Definitions and structural lemmas for Bridge Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LocalInduction/BridgeInd.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_47.hex_7d.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsGal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.L2
variable {l : ℕ} [Fact l.Prime]
structure ArithTied (P : LocPrime l) : Prop where
  val : ∀ (LL : FinExt l) (x : ↥LL.1) (q : ℚ),
    P.v LL x = ((q : ℚ) : WithTop ℚ) ↔ ‖((x : ↥LL.1) : Om l)‖ = (l : ℝ) ^ (-(q : ℝ))
def BridgeInd {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (A : ValuationSubring Ω) : Prop :=
  ∀ x : Ω, x ∈ A ↔ ‖Bw.j x‖ ≤ 1
def vrep {K LL : FinExt l} {m : ℕ} (r : ↥(GK K) →* GL (Fin m) ↥LL.1) :
    Representation ↥LL.1 ↥(GK K) (Fin m → ↥LL.1) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin m) (Fin m) ↥LL.1 ≃ₐ[↥LL.1] _) : _ →* _).comp ((Units.coeHom _).comp r)
structure LocTied (D : D7) where
  arith : ∀ (l : ℕ) [Fact l.Prime], ArithTied (D.loc l)

  nbr : ∀ (i : D.nd.Loc) (w : PlE D.host) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    BridgeInd (D.nbr i w hw) (D.nd.plOm.1 w)
  ntwbr : ∀ (i : D.ntw.Tw) (w : PlE D.host) (hw : w ∈ placesOver D.host.E (D.ntw.l i)),
    BridgeInd (D.ntwbr i w hw) (D.nd.plOm.1 w)
def LocTiedP (D : D7) : Prop := Nonempty (LocTied D)
end Formalism.L2


