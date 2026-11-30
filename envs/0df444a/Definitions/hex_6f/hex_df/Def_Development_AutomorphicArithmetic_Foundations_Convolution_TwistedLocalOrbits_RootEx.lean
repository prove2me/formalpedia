-- Prove2me | Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:13:25.350316+00:00
-- url     : https://prove2.me/theorems/6fdf1dbc-8bd1-50c2-b870-ca4731c3c533
-- title:
--   Root Ex
-- statement:
--   Definitions and structural lemmas for Root Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/RootEx.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc.RootExistence
section Bound
variable {E : Type} [Field E] [ValuativeRel E] {n : ℕ}
def Bd (c : ValueGroupWithZero E) (M : Matrix (Fin n) (Fin n) E) : Prop :=
  ∀ i j, valuation E (M i j) ≤ c
variable {a b c : ValueGroupWithZero E} {M N : Matrix (Fin n) (Fin n) E}
end Bound
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
end UpperTheory.ConvolutionTheory.Loc.RootExistence


