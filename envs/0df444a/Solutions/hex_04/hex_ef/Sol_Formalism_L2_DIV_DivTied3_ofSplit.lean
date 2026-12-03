-- Prove2me | solution 1 for Formalism.L2.DIV.DivTied3.ofSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:01:39.981946+00:00
-- url     : https://prove2.me/submissions/a4fdcab3-aa4b-4e1c-b57b-011769aac784

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
variable (D : Formalism.BasicNotions.D7) {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  (A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T m)
variable {D A3} {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ}
  {Zs : DefSub A3.fam3.amb3} {S0 : IndefData (A3.side3 P0 ψ0 Zs)} {S1 : IndefData (A3.side3 Ps ψs Zs)}
  {X0 : Formalism.BasicNotions.BaseLevelRowSide D} {Dc : DefCols (A3.side3 Ps ψs Zs)} {Sp : SPer Dc} {C : ColData Dc Sp S1}
  {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin (Dc.a u) → D.what₂.LL)} {I : DivisionCompatibilityDataThreeSided D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 Dc}
namespace Formalism.L2.DIV
namespace DivTied3
theorem _root_.solution (hD : DivDef3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I) (hR : DivRows3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I) :
    DivTied3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I where
  ranks := hD.ranks
  grp := hD.grp
  tup := hD.tup
  mu1 := hD.mu1
  sharp := ⟨hR.sharpRR, hD.sharp.forms, hD.sharp.Mtilde, hD.sharp.iota⟩
  base := ⟨hR.baseRR, hD.base.forms, hD.base.Mtilde, hD.base.iota⟩
  mt := ⟨hD.mt.forms, hD.mt.lat, hR.divisionRows_rationalLift⟩
  th := ⟨hD.th.li, hD.th.span, hD.th.lat, hR.thTheta⟩
  num := hR.num
  cols := ⟨hD.cols.wU_bij, hD.cols.Nu, hR.colsBk⟩
end DivTied3
end Formalism.L2.DIV
