-- Prove2me | solution 1 for P2M_UpperTheory_Kun_c__d_67aa415c346b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:26.531596+00:00
-- url     : https://prove2.me/submissions/ba78d0e8-ad60-42a8-ba50-182c924d373b

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
import Theorems.hex_d8.hex_b1.Thm_UpperTheory_Kun_map_map
import Theorems.hex_15.hex_d6.Thm_UpperTheory_Kun_sh_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.Kun
variable {R : Type} [CommRing R]
namespace UpperTheory.Kun
theorem _root_.solution {I Q : Cx R} {T : Scheme.{0}} (s t : ℤ) (x : Sec ((LL I Q).X s) T) :
    c₂ (Sec.map ((LL I Q).d s t) x) = - Sec.map (Q.d (s + -1) (t + -1)) (c₂ x) := by
  have h := (biprod.snd : LL I Q ⟶ sh Q).comm s t
  have e : ((biprod.snd : LL I Q ⟶ sh Q).f s) ≫ (sh Q).d s t =
      -(((biprod.snd : LL I Q ⟶ sh Q).f s) ≫ (show (sh Q).X s ⟶ (sh Q).X t from Q.d (s + -1) (t + -1))) := by
    rw [sh_d]
    exact Preadditive.comp_neg _ _
  change Sec.map _ (Sec.map _ x) = _
  rw [map_map, ← h, e]
  rfl
end UpperTheory.Kun
