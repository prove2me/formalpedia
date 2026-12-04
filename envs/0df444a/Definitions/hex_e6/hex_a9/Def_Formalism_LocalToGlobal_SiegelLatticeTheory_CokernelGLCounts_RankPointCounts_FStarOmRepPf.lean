-- Prove2me | Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:36.367317+00:00
-- url     : https://prove2.me/theorems/e6a995aa-dfa4-5af2-bd02-eab2f9993a4c
-- title:
--   FStar Om Rep Pf
-- statement:
--   Definitions and structural lemmas for FStar Om Rep Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmRepPf.lean

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
namespace OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
section NL
variable {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
end NL
section DC
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} (F : LFlag S r T)
def Inv (Ωγ : S.V) (F₁ : LFlag S r T') : Prop := ∃ v, OmV F.fl F₁.fl v ∧ v - Ωγ ∈ Xsp F
def QU (F₁ : LFlag S r T') : Prop :=
  ∀ d ∈ Submodule.span E (Set.range F₁.fl.fvec), (∀ a, S.hT (F.fl.fvec a) d = 0) → d = 0
variable {F}
end DC
section Pair
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E}
end Pair
end OmR
open OmR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar


