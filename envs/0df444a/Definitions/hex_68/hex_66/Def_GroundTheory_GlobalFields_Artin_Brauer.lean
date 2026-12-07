-- Prove2me | Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
-- name    : GroundTheory_GlobalFields_Artin_Brauer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:39.049127+00:00
-- url     : https://prove2.me/theorems/68666d5f-3682-59ba-be87-a27c271efee3
-- title:
--   Brauer
-- statement:
--   Definitions and structural lemmas for Brauer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Brauer.lean

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set
namespace GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable (K L) in
open Classical in

def continuedArtinL (f : Gal(L/K) → ℂ) : ℂ → ℂ :=
  if h : ∃ F : ℂ → ℂ, MeromorphicNFOn F univ ∧ ∀ s : ℂ, 1 < s.re → F s = artinL K L f s then
    h.choose else 0
section Subgroup
variable (H : Subgroup Gal(L/K))
def fixedFieldChar (l : H →* ℂˣ) : Gal(L/fixedField H) →* ℂˣ :=
  l.comp (Artin.fixedFieldMulEquiv H).symm.toMonoidHom
end Subgroup
section Product
variable [Fintype Gal(L/K)] {ι : Type*} [Fintype ι] {H : ι → Subgroup Gal(L/K)} [∀ i, Fintype (H i)]
  (c : ι → ℤ) (l : ∀ i, H i →* ℂˣ)
end Product
section Virtual
variable [Fintype Gal(L/K)]
open GroundTheory.LocalField
end Virtual
end GroundTheory.Global


