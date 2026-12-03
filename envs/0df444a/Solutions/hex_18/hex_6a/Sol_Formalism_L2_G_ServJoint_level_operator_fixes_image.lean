-- Prove2me | solution 1 for Formalism.L2.G.ServJoint.level_operator_fixes_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:38:47.127589+00:00
-- url     : https://prove2.me/submissions/ed334557-6343-4008-8076-df9d7ada33ce

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_83.hex_8c.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_LevelOperatorFixesImage
import Theorems.hex_f6.hex_d1.Thm_Formalism_L2_G_ServJoint_lvlOp_V0E
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {D : Formalism.BasicNotions.D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn D.what₂.LL G Pl0 T m}
namespace Formalism.L2.G.ServJoint
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb) (t : T)
    (F : Fin ((A.side P ψ Zs).nV t) → D.what₂.LL) :
    (rE D A P ψ t).mulVec ((rV0 D A P ψ t).mulVec F) = (rV0 D A P ψ t).mulVec F :=
  lvlOp_V0E (A.fam.R t).S (A.fam.R t).r A.fam.X P ψ hOk.conj ((hOk.what₂ t).hpos _) (hOk.what₂ t).act hOk.irr F
end Formalism.L2.G.ServJoint
