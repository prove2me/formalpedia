-- Prove2me | Definitions.hex_4d.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_DiscPointwise
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_DiscPointwise
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T07:41:44.963723+00:00
-- url     : https://prove2.me/theorems/4d5dccbe-c2fb-5420-9e6d-19d5edce876b
-- title:
--   Disc Pointwise
-- statement:
--   Definitions and structural lemmas for Disc Pointwise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/DiscPointwise.lean

import Definitions.hex_c3.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscBDefs
import Definitions.hex_9a.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TraceFib
import Definitions.hex_48.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AeEvTNeZero
import Definitions.hex_99.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TraceGramDetNeZero
import Definitions.hex_27.hex_3b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HadamardGram
import Definitions.hex_9a.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HNormPts
import Definitions.hex_64.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GeneratorNeZeroOfHeight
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


