-- Prove2me | Definitions.hex_ee.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:21:45.956518+00:00
-- url     : https://prove2.me/theorems/eee5142e-30ca-518b-a329-1ceb87df160c
-- title:
--   Monodromy Free Sum Irreducibles
-- statement:
--   Definitions and structural lemmas for Monodromy Free Sum Irreducibles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonodromyFreeSumIrreducibles.lean

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_72.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStableIsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
  GlobalTheory.LocLanglands Module
namespace GlobalTheory.WeilDeligne.IrrDecomp
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end GlobalTheory.WeilDeligne.IrrDecomp


