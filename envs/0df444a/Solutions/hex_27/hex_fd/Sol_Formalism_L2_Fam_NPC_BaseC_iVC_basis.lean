-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.BaseC.iVC_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:06:06.112277+00:00
-- url     : https://prove2.me/submissions/8477e674-9842-4f14-99de-22b6c0219854

import Definitions.hex_ea.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Formalism.BasicNotions.Loc TensorProduct
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
variable {what₂} (X : CoefIn what₂)
namespace Formalism.L2.Fam.NPC.BaseC
theorem _root_.solution (j : ℕ) (w : what₂.places.Pl)
    (b : Module.Basis (Module.Free.ChooseBasisIndex what₂.LL (what₂.MtL (what₂.muTw w) j)) what₂.LL (what₂.MtL (what₂.muTw w) j)) :
    LinearIndependent (FractionRing (OcC X j w)) (fun a => iVC X j w (b a)) ∧
      Submodule.span (FractionRing (OcC X j w)) (Set.range fun a => iVC X j w (b a)) = ⊤ := by
  have e : (fun a => iVC X j w (b a)) = fun a => b.baseChange (FractionRing (OcC X j w)) a := by
    funext a
    rw [Module.Basis.baseChange_apply]
    rfl
  rw [e]
  exact ⟨(b.baseChange _).linearIndependent, (b.baseChange _).span_eq⟩
end Formalism.L2.Fam.NPC.BaseC
