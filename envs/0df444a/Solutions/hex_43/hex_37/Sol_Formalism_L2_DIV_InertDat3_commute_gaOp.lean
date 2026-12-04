-- Prove2me | solution 1 for Formalism.L2.DIV.InertDat3.commute_gaOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:49.384855+00:00
-- url     : https://prove2.me/submissions/c1dbeb76-dff4-47e6-8633-f13e0ecfbfb4

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF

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
open Formalism.L2.DIV.InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.InertDat3
theorem _root_.solution {s : ℕ} (h : B.Ok s) (hD : D.Ok3) (a : MonoidAlgebra K G) (k : D.OpIx) :
    Commute (D.opAll k) (B.S.gaOp B.r a) := by
  have hT : ∀ g, Commute (D.opAll k) (B.r g) := by
    rcases k with i | k
    · exact fun g => h.opG i g
    · exact fun g => hD.opG k g
  unfold CSD.gaOp
  exact Commute.sum_right _ _ _ fun t _ => (hT t).smul_right _
end Formalism.L2.DIV.InertDat3
