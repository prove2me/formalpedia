-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wGam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:53:54.814736+00:00
-- url     : https://prove2.me/submissions/b1e2ea39-fc1f-4d3a-a0c7-a33195494d7b

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_6f.hex_5f.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mapmap_inj
import Theorems.hex_b0.hex_80.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mapmap_one
import Theorems.hex_93.hex_a1.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wCocycle
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatWGam := by
  intro ℓ _ As AA WC _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ M0 h0 W γ σ hfix hinj hσ k i
  obtain ⟨c1, c2⟩ := wCocycle ℓ As AA WC jA ι φ Gg H act GK inc r ρ πs ξ M0 h0 W hfix
  induction k with
  | zero =>
    have h1 : W.Gm 1 = 1 := by
      apply mapmap_inj jA ι hinj
      rw [c1, mapmap_one]
    rw [pow_zero, h1, Function.iterate_zero, id]
    ext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  | succ k ih =>
    have h1 : W.Gm (γ ^ (k + 1)) = (W.Gm (γ ^ k)).map σ * W.Gm γ := by
      apply mapmap_inj jA ι hinj
      rw [pow_succ', c2, Matrix.map_mul, Matrix.map_mul]
      congr 1
      ext a b
      simp [Matrix.map_apply, hσ]
    rw [Function.iterate_succ_apply', ih, h1]
    ext j
    simp [gamN, Matrix.vecMul, dotProduct, Matrix.mul_apply]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
