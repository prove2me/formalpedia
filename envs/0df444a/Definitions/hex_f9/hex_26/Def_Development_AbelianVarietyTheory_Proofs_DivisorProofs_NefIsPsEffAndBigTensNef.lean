-- Prove2me | Definitions.hex_f9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIsPsEffAndBigTensNef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefIsPsEffAndBigTensNef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:18:57.090317+00:00
-- url     : https://prove2.me/theorems/f9268e55-f5e6-5a6f-ad34-969df93347ea
-- title:
--   Nef Is Ps Eff And Big Tens Nef
-- statement:
--   Definitions and structural lemmas for Nef Is Ps Eff And Big Tens Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefIsPsEffAndBigTensNef.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {B N P : LB X}
end GlobalTheory


