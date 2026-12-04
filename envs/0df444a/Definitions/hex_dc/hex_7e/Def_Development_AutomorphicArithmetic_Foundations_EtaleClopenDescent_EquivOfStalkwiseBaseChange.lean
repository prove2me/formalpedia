-- Prove2me | Definitions.hex_dc.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EquivOfStalkwiseBaseChange
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EquivOfStalkwiseBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:31:07.35701+00:00
-- url     : https://prove2.me/theorems/dc7e6eaa-6bd1-53a2-9441-76b5d581af26
-- title:
--   Equiv Of Stalkwise Base Change
-- statement:
--   Definitions and structural lemmas for Equiv Of Stalkwise Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EquivOfStalkwiseBaseChange.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceDescentLocalEquivalenceStatement
import Definitions.hex_a8.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringsRefineOfCechConervePropertyStatement
import Definitions.hex_be.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEtaleCechNerveResolutionOfSurjectiveStatement
import Definitions.hex_ef.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceOfStrictlyHenselianStaStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
def covE (S : Scheme.{0}) : MorphismProperty (S.Etale)ᵒᵖ := fun _ _ g => Surjective g.unop.left
instance (S : Scheme.{0}) : (covE S).IsStableUnderComposition where
  comp_mem f g hf hg := by
    have hf' : Surjective f.unop.left := hf
    have hg' : Surjective g.unop.left := hg
    change Surjective (f ≫ g).unop.left
    have : (f ≫ g).unop.left = g.unop.left ≫ f.unop.left := rfl
    rw [this]
    infer_instance
noncomputable def etHom {S : Scheme.{0}} (U : (S.Etale)ᵒᵖ) (V : Over S) (hV : Etale V.hom)
    (h : V ⟶ (Scheme.Etale.forget S).obj U.unop) :
    U ⟶ op (@Scheme.Etale.mk S _ V.hom hV) :=
  ((Scheme.Etale.forget S).preimage
    (X := @Scheme.Etale.mk S _ V.hom hV) (Y := U.unop) h).op


