-- Prove2me | solution 1 for GlobalTheory.T.exists_bundle_on_admissible_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:27:33.213055+00:00
-- url     : https://prove2.me/submissions/62440cd8-8eb3-477b-9fe9-63a87e7e5814

import Mathlib
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModel
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModelStatement
import Theorems.hex_c1.hex_93.Thm_GlobalTheory_ZH_exists_isEE_of_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (U₀ : M.Z.Opens), S.HasTests → S.admitted M U₀ → ∃ EE : M.Lat S.J, S.IsEE M U₀ EE ∧ (∀ z : M.Z, IsClosed ({z} : Set M.Z) → EE.E z = Submodule.span (M.O z) {v | ∃ (c : S.TT M z →+ ZMod S.N) (k : _) (x₀ : S.Gam) (i : S.J), M.Div (S.FF (S.TT M z) c) k z ∧ x₀ ∈ S.supI M z ∧ v = fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i)}) := by
  first | exact @GlobalTheory.ZH.exists_isEE_of_adm | exact GlobalTheory.ZH.exists_isEE_of_adm | (intros; apply GlobalTheory.ZH.exists_isEE_of_adm <;> assumption)
end _root_.GlobalTheory.T
