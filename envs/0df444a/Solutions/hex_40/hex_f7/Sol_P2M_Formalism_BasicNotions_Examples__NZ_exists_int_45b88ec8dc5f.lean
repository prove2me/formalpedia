-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_exists_int_45b88ec8dc5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:32:26.841487+00:00
-- url     : https://prove2.me/submissions/384a120c-9927-4263-8a3c-5f5d741c6125

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0c.hex_24.Thm_Formalism_MainNotions_Inhab_val_nonneg_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (c : 𝓞 D.what₂.LL) : ∃ r : C.Ok (E.twI w) 1,
    E.embW w (c : D.what₂.LL) = algebraMap (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)) r := by
  obtain ⟨r, hr⟩ := (E.embW_w w (c : D.what₂.LL)).mp
    ((val_nonneg_iff D w _).mpr ((D.plEq w).valuation_le_one c))
  exact ⟨r, hr.symm⟩
end Formalism.BasicNotions.Examples₂.NZ
