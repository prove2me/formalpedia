-- Prove2me | solution 1 for GlobalTheory.AboveL.Model.resTo_resTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:31.68076+00:00
-- url     : https://prove2.me/submissions/9282d248-ea6c-4688-8792-e81ff332c87e

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MonodromyZeroIffRestricts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.AboveL GlobalTheory.AboveL.Model
namespace GlobalTheory.AboveL.Model
theorem _root_.solution {K L M Ω : Type} [Field K] [Field L] [Field M] [Field Ω] [Algebra K Ω] [Algebra L Ω] [Algebra M Ω]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L Ω] [IsScalarTower L M Ω] [IsScalarTower K M Ω]
    {X : Type} [Monoid X] (r : G K Ω →* X) : resTo M (resTo L r) = resTo M r := by
  ext g; rfl
end GlobalTheory.AboveL.Model
