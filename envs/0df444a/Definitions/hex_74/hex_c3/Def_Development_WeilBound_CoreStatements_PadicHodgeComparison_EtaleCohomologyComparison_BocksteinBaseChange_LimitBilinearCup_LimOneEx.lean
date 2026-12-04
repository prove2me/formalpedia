-- Prove2me | Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:17:41.265783+00:00
-- url     : https://prove2.me/theorems/74c308c5-d570-5783-b289-3260351b9d1e
-- title:
--   Lim One Ex
-- statement:
--   Definitions and structural lemmas for Lim One Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/LimOneEx.lean

import Mathlib
import Definitions.hex_e7.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsCrystallineChernClassLimit
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Theorems.hex_ca.hex_0a.Thm_CrystallineSemistableComparison_CupAbs_om_cup
import Theorems.hex_ab.hex_54.Thm_CrystallineSemistableComparison_P_cup_bilin
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory TensorProduct
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace PlusCup
def lev (r : Res l K) (M : Model l K) (i j m : ℕ) :
    (Wc.HS l (B.schFn M.p) r.ρ i).M m →ₗ[WittVector l r.k] (Wc.HS l (B.schFn M.p) r.ρ j).M m →ₗ[WittVector l r.k]
      (Wc.HS l (B.schFn M.p) r.ρ (i + j)).M m :=
  (P.cup_bilin (CH.mulP (Wc.OA l (B.schFn M.p) r.ρ m)) (rfl : i + j = i + j)).choose
theorem lev_eq (r : Res l K) (M : Model l K) (i j m : ℕ) (x : (Wc.HS l (B.schFn M.p) r.ρ i).M m)
    (y : (Wc.HS l (B.schFn M.p) r.ρ j).M m) :
    lev r M i j m x y = (CH.mulP (Wc.OA l (B.schFn M.p) r.ρ m)).cup rfl x y :=
  (P.cup_bilin (CH.mulP (Wc.OA l (B.schFn M.p) r.ρ m)) (rfl : i + j = i + j)).choose_spec x y
theorem lev_comm (r : Res l K) (M : Model l K) (i j m : ℕ) (x : (Wc.HS l (B.schFn M.p) r.ρ i).M (m + 1))
    (y : (Wc.HS l (B.schFn M.p) r.ρ j).M (m + 1)) :
    (Wc.HS l (B.schFn M.p) r.ρ (i + j)).r m (lev r M i j (m + 1) x y) =
      lev r M i j m ((Wc.HS l (B.schFn M.p) r.ρ i).r m x) ((Wc.HS l (B.schFn M.p) r.ρ j).r m y) := by
  rw [lev_eq, lev_eq]
  exact CupAbs.om_cup (Wc.redM l (B.schFn M.p) r.ρ m) (RingHom.id _) (Wc.red_mk l r.k m) rfl x y
def limCup (r : Res l K) (M : Model l K) (i j : ℕ) :
    Pb.Lim r M i →ₗ[WittVector l r.k] Pb.Lim r M j →ₗ[WittVector l r.k] Pb.Lim r M (i + j) :=
  CupAbs.limBil (lev r M i j) (lev_comm r M i j)
end PlusCup
end CrystallineSemistableComparison


