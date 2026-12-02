-- Prove2me | Definitions.hex_53.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtMain
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtMain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T11:16:38.339687+00:00
-- url     : https://prove2.me/theorems/5385fecb-55b5-501d-acf2-800f120ffa43
-- title:
--   Ht Main
-- statement:
--   Definitions and structural lemmas for Ht Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/HtMain.lean

import Definitions.hex_d7.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GenericSectionOfAxioms
import Definitions.hex_02.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtArith
import Definitions.hex_61.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Imports
import Definitions.hex_63.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UniformizerOfResidueIndep
import Definitions.hex_d7.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GoodPrimesProperties
import Definitions.hex_47.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormFactorizationClause
import Definitions.hex_60.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ComponentFormProperties
import Definitions.hex_df.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IntNsg
import Definitions.hex_ae.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HFour
import Definitions.hex_54.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HeightMinMaxFormula
import Definitions.hex_66.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HSix
import Definitions.hex_b4.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SumLogHeightUpperBound
import Definitions.hex_95.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HSeven
import Definitions.hex_9c.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NlNonnegFin
import Theorems.hex_2d.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_HeightMinMaxFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
namespace Data
variable (d : Data K ι Ω WT A)
end Data
end ReciprocityTheory.ChartRestriction.G.T0


