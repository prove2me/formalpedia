-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueBL.lim_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:47.583518+00:00
-- url     : https://prove2.me/submissions/2d85a087-73e4-46bd-9cb1-c8ef9d748a51

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_06.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_LimSurjFil
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueBL
variable {R : Type} [CommRing R]
variable {Γ Γ' : Type} {S S' : ℕ → Sys.{1} R} {σ : Γ → R →+* R} {σ' : Γ' → R →+* R}
  {act : ∀ j g, Sys.Hom (S j) (S j) (σ g)} {act' : ∀ j g, Sys.Hom (S' j) (S' j) (σ' g)}
  {one : ∀ n, (S 0).M n} {one' : ∀ n, (S' 0).M n}
  {cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n} {cup' : ∀ n i j, (S' i).M n → (S' j).M n → (S' (i + j)).M n}
namespace CrystallineSemistableComparison.GlueBL
theorem _root_.solution (φ : ∀ j, Sys.Hom (S j) (S' j) (RingHom.id R)) (ho : ∀ n, (φ 0).f n (one n) = one' n)
    (x : (limAlg S act one cup).N 0) (hx : (limAlg S act one cup).one x) :
    (limAlg S' act' one' cup').one ((φ 0).lim x) := fun n =>
  (congrArg ((φ 0).f n) (hx n)).trans (ho n)
end CrystallineSemistableComparison.GlueBL
