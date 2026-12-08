-- Prove2me | Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
-- name    : Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T06:59:37.948028+00:00
-- url     : https://prove2.me/theorems/90ea2783-ed39-51d9-b51a-477d21f5d2b8
-- title:
--   Joint EInt List
-- statement:
--   Definitions and structural lemmas for Joint EInt List, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_db.hex_bb.Thm_Formalism_MainNotions_G_Joints_polIsoDecompB_of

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
namespace Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
section Sets
variable {r J : ℕ} (nL : ZMod J → ℕ)
end Sets
section Inst
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
abbrev NIdx := Σ j : ZMod J, Fin (Dt.nL j + r + 1)
def eeN (i : NIdx Dt) : (Fin K → ℤ) → Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) :=
  Classical.choose (Formalism.MainNotions.G.Joints.polIsoDecompB_of D (Formalism.MainNotions.G.GLWeightTheory.weight_condition_from_integral_form D) (KK O) (TL J Dt.nL r)
    Dt.trueLet K (NSet Dt.nL i.1 i.2.val))
def costN (dNo : TL J Dt.nL r → ℕ) (i : NIdx Dt) : ℕ :=
  N0 K * Nat.log p (2 * degIn dNo (NSet Dt.nL i.1 i.2.val) + K - 1)
end Inst
section VBB
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
end VBB
section Greedy
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
end Greedy
end Formalism.MainNotions.TestSideWords


