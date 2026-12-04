-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Geo.ro_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:08.244664+00:00
-- url     : https://prove2.me/submissions/bd0238ab-d21e-40a6-ba01-c3459ffa774c

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_11.hex_c5.Thm_Formalism_L2_SG_TermOp_Vanish_ROset_countable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.IdBlocks2.Geo
theorem _root_.solution (hN : Formalism.L2.SG.TermOp.Vanish.NLamNinf) {D : D7} (X : HidaSetting D) {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
    (t : GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') :
    (ROinf t).Countable ∧ (∀ a ∈ ROinf t, ∀ b ∈ ROinf t, a * b ∈ ROinf t) ∧ (∀ a ∈ ROinf t, a⁻¹ ∈ ROinf t) ∧
      ROinf t ⊆ X.NinfU u := by
  refine ⟨Vanish.ROset_countable X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin,
    fun a ha b hb => (Vanish.ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin).mul_mem ha hb,
    fun a ha => (Vanish.ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin).inv_mem ha, ?_⟩
  rintro _ ⟨x, n, hx, rfl, hn, -⟩
  exact hN D X u t.lam x n hx hn
end Formalism.L2.SG.Pf.IdBlocks2.Geo
