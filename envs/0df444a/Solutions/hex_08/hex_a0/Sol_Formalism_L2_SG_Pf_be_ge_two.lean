-- Prove2me | solution 1 for Formalism.L2.SG.Pf.be_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:29:32.55496+00:00
-- url     : https://prove2.me/submissions/745aaeb4-02d9-45f9-8ce8-ac2355d6a70e

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_3d.hex_76.Thm_Formalism_L2_SG_Pf_BBne_class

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
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {t : Term V M r} (hB : BBne (H := H) t) (hF : Finite (BB H t)) : 2 ≤ be H t := by
  obtain ⟨y, hy, _⟩ := BBne_class hB
  have : Nontrivial (BB H t) := ⟨⟨_, 0, hy⟩⟩
  have := Finite.one_lt_card_iff_nontrivial.2 this
  unfold be
  omega
end Formalism.L2.SG.Pf
