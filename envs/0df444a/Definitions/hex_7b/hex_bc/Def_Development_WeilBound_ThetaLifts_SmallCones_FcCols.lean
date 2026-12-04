-- Prove2me | Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
-- name    : Development_WeilBound_ThetaLifts_SmallCones_FcCols
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:55:28.407844+00:00
-- url     : https://prove2.me/theorems/7bbc008f-3803-5a9a-8ad0-ab930b236046
-- title:
--   Fc Cols
-- statement:
--   Definitions and structural lemmas for Fc Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/FcCols.lean

import Definitions.hex_ee.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfParH
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKCT.Unf
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT.Fr PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.SW (hypJ)
section Ring
variable {K : Type} [CommRing K]
def fc {n m : ℕ} (x y : Fin n → K) (ι : Matrix (Fin n) (Fin m) K) : Matrix (Fin n) (Fin (m + 2)) K :=
  Matrix.of fun i => Fin.cons (x i) (Fin.cons (y i) (ι i))
end Ring
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
end PositivityTheory.ThKCT.Unf
end


