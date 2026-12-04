-- Prove2me | Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:49:18.881622+00:00
-- url     : https://prove2.me/theorems/cf0521ee-012e-5ec1-9307-68e0a8004d70
-- title:
--   Ad Places
-- statement:
--   Definitions and structural lemmas for Ad Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdPlaces.lean

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9a.hex_30.Thm_GlobalTheory_AdIsom_isPlIdem_idem
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_66.hex_71.Thm_GlobalTheory_StdFrames_cpt_ext
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_StdFrames_toAd_spec
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions IsDedekindDomain NumberField Matrix Formalism.L2.DIV Formalism.IndefR.Lev GlobalTheory.StdFrames GlobalTheory.AdIsom
open scoped TensorProduct
namespace GlobalTheory.LevNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
@[reducible] def kField {E : Type} [Field E] [NumberField E] (Q : Pl E) : Field (kP Q) :=
  haveI := Q.isMaximal
  Ideal.Quotient.field Q.asIdeal
attribute [local instance] kField
def adPlaces (D : D7) : PlaceSys (EAf D) (Formalism.L2.Herm.intAf D.host.F D.host.E) (Pl D.host.E) (fun Q => kP Q)
    (fun Q => resS D.host.F Q) where
  K Q := Q.adicCompletion D.host.E
  O Q := Q.adicCompletionIntegers D.host.E
  p Q := cpt Q
  e Q := idem Q
  surj Q x := by
    classical
    obtain ⟨z, hz⟩ := GlobalTheory.AdeleBaseChange.map_surjective (toAd_spec D)
      (⟨Pi.single Q x, by
        refine Filter.mem_of_superset (Set.finite_singleton Q).compl_mem_cofinite fun Q' h => ?_
        show (Pi.single Q x : ∀ v : Pl D.host.E, v.adicCompletion D.host.E) Q' ∈ Q'.adicCompletionIntegers D.host.E
        rw [Pi.single_eq_of_ne h]
        exact zero_mem _⟩ : FiniteAdeleRing (𝓞 D.host.E) D.host.E)
    refine ⟨z, ?_⟩
    change toAd D z Q = _
    rw [hz]
    exact Pi.single_eq_same (M := fun v : Pl D.host.E => v.adicCompletion D.host.E) Q x
  e_self Q := ((isPlIdem_iff Q _).1 (isPlIdem_idem Q)).1
  e_ne Q := ((isPlIdem_iff Q _).1 (isPlIdem_idem Q)).2
  ext a h := cpt_ext fun Q => by rw [h Q, map_zero]
  int a := mem_OA a
  fin a := Filter.eventually_cofinite.1 (toAd D a).2
  r_surj Q y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, resS_oToS Q x⟩
  r_ker Q s := (resS_eq_zero_iff_cpt Q s).trans
    ((Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one)
end GlobalTheory.LevNorm
end


