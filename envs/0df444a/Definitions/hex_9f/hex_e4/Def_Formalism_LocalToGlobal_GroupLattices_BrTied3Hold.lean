-- Prove2me | Definitions.hex_9f.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_BrTied3Hold
-- name    : Formalism_LocalToGlobal_GroupLattices_BrTied3Hold
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:01:55.964175+00:00
-- url     : https://prove2.me/theorems/9fe4f181-c849-544a-b073-553e7870cb30
-- title:
--   Br Tied3 Hold
-- statement:
--   Definitions and structural lemmas for Br Tied3 Hold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/BrTied3Hold.lean

import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
namespace Formalism.L2.G.ServJointF
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
def brOf3 (P : Formalism.L2.Rows.RowSideFamily ex) : ColBrF D where
  Bs := P.A3.fam3.base3
  Df1 := P.A3.side3 P.Ps P.ψs P.Zs
  Dc := P.Dc
  wU := P.I.wU
  eNu := fun u x => P.I.eNu u x
  tup := P.I.tup
  eV := fun t F => P.I.jA t ((rV0 D P.A3.A P.Ps P.ψs t).mulVec F)
  tz := (P.A3.indefDown P.S0).μ
section Gen
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ} {A3 : FamIn3 D.what₂.LL G Pl0 I0 Ty T m}
  {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ} {X0 : Formalism.BasicNotions.BaseLevelRowSide D}
end Gen
end Formalism.L2.G.ServJointF
end


