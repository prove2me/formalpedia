-- Prove2me | solution 1 for Formalism.L2.DIV.DivTied3.toDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:24:53.074506+00:00
-- url     : https://prove2.me/submissions/7f5a29f7-ab97-42fa-88d5-cc013712eb77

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
theorem _root_.solution (H : DivTied3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I) : DivDef3 D A3 P0 ψ0 Ps ψs Zs S0 S1 X0 C NuC I where
  ranks := H.ranks
  grp := H.grp
  tup := H.tup
  mu1 := H.mu1
  sharp := ⟨H.sharp.forms, H.sharp.Mtilde, H.sharp.iota⟩
  base := ⟨H.base.forms, H.base.Mtilde, H.base.iota⟩
  mt := ⟨H.mt.forms, H.mt.lat⟩
  th := ⟨H.th.li, H.th.span, H.th.lat⟩
  cols := ⟨H.cols.wU_bij, H.cols.Nu⟩
end DivTied3
end Formalism.L2.DIV
