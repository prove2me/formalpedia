-- Prove2me | solution 2 for GlobalTheory.ChernMeas.chernPoly_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:48:05.347931+00:00
-- url     : https://prove2.me/submissions/e563f6df-f00a-408e-9aba-d67c4b1bf434

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensity
import Theorems.hex_12.hex_cf.Thm_GlobalTheory_ChernMeas_charpolyRev_map
import Theorems.hex_5b.hex_72.Thm_GlobalTheory_ChernMeas_curvPoly_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChernMeas
namespace GlobalTheory.ChernMeas
theorem _root_.solution {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (k : ℕ) :
    (fun v => chernPoly G v k) ∈ measPoly (V n) (Fin n × Fin n) := by
  let M : Matrix r r (measPoly (V n) (Fin n × Fin n)) := Matrix.of fun i j => ⟨_, curvPoly_mem G i j⟩
  have e : (fun v => chernPoly G v k) = ((Matrix.charpolyRev (-M)).coeff k).1 := by
    funext v
    have h : -curvPoly G v = (-M).map (evalAt v).toRingHom := by
      ext i j : 2
      rfl
    rw [chernPoly, h, charpolyRev_map, Polynomial.coeff_map]
    rfl
  rw [e]
  exact Subtype.property _
end GlobalTheory.ChernMeas
