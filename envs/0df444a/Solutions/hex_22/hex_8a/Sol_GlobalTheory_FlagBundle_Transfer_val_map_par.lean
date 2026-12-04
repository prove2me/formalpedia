-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Transfer.val_map_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:31:31.34234+00:00
-- url     : https://prove2.me/submissions/b83ecccf-34c3-48f2-b7e9-247bef0c533e

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_FlagBundle_Transfer_sp_specializes
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_2b.Thm_GlobalTheory_FlagBundle_Par_map_of
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GrSum.map_of



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F]
namespace GlobalTheory.FlagBundle.Transfer
theorem _root_.solution {Y : Var F} {K : Type} [Field K] (p : Sp K ⟶ Y.X) {k : ι → ℕ} {g : Mat m Y.Fn}
    (hg : Par k ((ratOf Y).O (p (IsLocalRing.closedPoint K))).toSubring g) :
    Par k ⊤ (g.map ((ratOf Y).val p)) :=
  hg.map_of _ (RatModel.valHomOf p _ (sp_specializes p)) fun _ => rfl
end GlobalTheory.FlagBundle.Transfer
