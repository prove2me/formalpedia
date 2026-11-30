-- Prove2me | Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
-- name    : Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:59:20.705397+00:00
-- url     : https://prove2.me/theorems/ee1a5d9e-2e4f-5ab5-88ca-ff0991e196d0
-- title:
--   Symbol Generator Data
-- statement:
--   Definitions and structural lemmas for Symbol Generator Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
section Sub
variable {A : Type} [CommRing A] {O : Type} [CommRing O] [Algebra O A] (S : Subalgebra O A)
def Spl (π a f : A) : Prop := ∃ H ∈ S, ∃ Y ∈ S, f = a * H + π * Y
end Sub
section Conc
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "AA" => MvPolynomial (TV n' (r + K)) O
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
def Ctx.SS : Subalgebra O AA := supported O (bc_St X.Fr (r + K))
def Ctx.DsO (s : ℤ) : AA := (topPairingMatrix p O X.Fr X.hH.2.2.1 s).det
def Ctx.DlM (j : ℤ) : Matrix (Fin r) (Fin r) AA :=
  Matrix.of fun l b : Fin r => MvPolynomial.X (posOf n' (X.Fr.fr j l.val), Fin.castAdd K b) ^ (p ^ (zF X.Fr j - X.Fr.fr j l.val).toNat)
def Ctx.DlO (j : ℤ) : AA := (X.DlM j).det
end Conc
end Formalism.MainNotions.G.symbolGeneratorData


