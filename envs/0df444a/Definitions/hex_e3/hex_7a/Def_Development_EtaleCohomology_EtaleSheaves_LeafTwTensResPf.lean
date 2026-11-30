-- Prove2me | Definitions.hex_e3.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensResPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTwTensResPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:32:30.734014+00:00
-- url     : https://prove2.me/theorems/e37a6569-5c74-4a25-adc9-b2f15351aa94
-- title:
--   Leaf Tw Tens Res Pf
-- statement:
--   Definitions and structural lemmas for Leaf Tw Tens Res Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensResPf.lean

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_85.hex_a7.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairTwistResolutionMul
import Mathlib.CategoryTheory.Abelian.Injective.Extend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafTwTensResPf
def LeafTensTwres : Prop := LateralTheory.EtaleFoundations.EtaleTensorPairTwistResolutionMul
def LeafResFlat : Prop := ∀ (q : ℕ) [NeZero q] (j t : ℤ), FlatS ((res (ZMod q) (tw q j)).X t)
instance resGE (q : ℕ) (i : ℤ) : (res (ZMod q) (tw q i)).IsStrictlyGE 0 := by
  unfold res InjectiveResolution.cochainComplex
  infer_instance
end LateralTheory.E.LeafTwTensResPf


