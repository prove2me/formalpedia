-- Prove2me | solution 1 for Formalism.L2.Col.pt_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:04.75087+00:00
-- url     : https://prove2.me/submissions/eb0d035f-d464-491d-b0bf-8ad065ef80b1

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution (ψ : hAlg O op →ₐ[O] O) (r : O) (h : algebraMap O (End K V) r ∈ hAlg O op) :
    pt ψ ⟨algebraMap O (End K V) r, h⟩ = algebraMap O K r := by
  have e : (⟨algebraMap O (End K V) r, h⟩ : hAlg O op) = algebraMap O (hAlg O op) r :=
    Subtype.ext (Subalgebra.coe_algebraMap _ r).symm
  rw [e, pt, AlgHom.commutes]
  rfl
end Formalism.L2.Col
