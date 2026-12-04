-- Prove2me | solution 1 for Formalism.L2.DIV.FamIn3.side_well_formed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:15.502707+00:00
-- url     : https://prove2.me/submissions/6e2121c0-efa7-4984-b312-0a5c771b24b6

import Mathlib
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.FamIn3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T : Type} {m : ℕ} (A3 : FamIn3 K G Pl0 I0 Ty T m)
namespace Formalism.L2.DIV.FamIn3
theorem _root_.solution {s : ℕ} (h : A3.fam3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub A3.fam3.amb3)
    (hst : Zs.Stable) (hin : Zs.InBlock) (hsep : A3.fam3.TypesSep3) : (A3.side3 P ψ Zs).WF := by
  first
  | exact DefFam3.side_well_formed h P ψ Zs hst hin hsep
  | exact A3.fam3.side_well_formed h P ψ Zs hst hin hsep
  | exact DefFam3.side_well_formed (F3 := A3.fam3) h P ψ Zs hst hin hsep
end Formalism.L2.DIV.FamIn3
