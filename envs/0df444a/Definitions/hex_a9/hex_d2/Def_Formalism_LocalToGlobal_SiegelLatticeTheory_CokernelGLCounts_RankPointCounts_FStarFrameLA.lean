-- Prove2me | Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:36:54.32852+00:00
-- url     : https://prove2.me/theorems/a9d23582-a814-5095-ad37-e21dc4daaab3
-- title:
--   FStar Frame LA
-- statement:
--   Definitions and structural lemmas for FStar Frame LA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E)
def gram {m n : Type*} (u : n → S.V) (v : m → S.V) : Matrix m n E := fun i j => S.hT (v i) (u j)
def comb {m n : Type*} [Fintype m] (u : m → S.V) (A : Matrix m n E) : n → S.V := fun j => ∑ i, A i j • u i
def om {r : ℕ} (f f' : Fin (r + 1) → S.V) : S.V := ∑ b, (gram S f' f).adjugate b (Fin.last r) • f' b
variable {S}
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
def solM {n : Type*} [Fintype n] (H : Matrix n n E) (k ℓ : n → E) : Matrix n n E :=
  (2 : E)⁻¹ • (H - vecMulVec (H *ᵥ k) (star ℓ) + vecMulVec ℓ (star k ᵥ* H))
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA


