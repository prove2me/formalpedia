-- Prove2me | solution 1 for GlobalTheory.RedQuot.semi_app_mulP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:20:34.944763+00:00
-- url     : https://prove2.me/submissions/13077260-8b3b-4639-ad04-f0eaeeb964d6

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_5f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusQuasiInverseScaling
import Theorems.hex_8e.hex_d1.Thm_GlobalTheory_ConstThickening_res_app
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_KS_DerMorK_res_app
import Theorems.hex_1e.hex_89.Thm_GlobalTheory_KS_DerMor_res_app
import Theorems.hex_d1.hex_d1.Thm_GlobalTheory_KS_GlueDer_res_app
import Theorems.hex_29.hex_d7.Thm_GlobalTheory_RedQuot_semi_mulBy
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RedQuot
open Coalgebra Bialgebra
namespace GlobalTheory.RedQuot
theorem _root_.solution {p : ℕ} {R R₀ : Type} [CommRing R] [CommRing R₀] {σ : R →+* R₀}
    {G : PDivGroup p R} {G₀ : PDivGroup p R₀} (s : SemiHom σ G₀ G) (n : ℕ) (a : G.A n) :
    s.app (n + 1) (G.mulP n a) = G₀.mulP n (s.app n a) := by
  obtain ⟨b, rfl⟩ := G.res_surjective n a
  rw [mulP_res, semi_mulBy, ← s.res_app, mulP_res]
end GlobalTheory.RedQuot
