-- Prove2me | solution 1 for GlobalTheory.PerfdLat.tateMap_dualBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:37:53.37279+00:00
-- url     : https://prove2.me/submissions/78f91b87-9977-49c6-a77f-45674aae2c63

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange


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
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
variable (O' : Type) [CommRing O'] [Algebra O O'] {G : PDivGroup p O}
namespace GlobalTheory.PerfdLat
theorem _root_.solution (χ : G.dual.Tate) :
    tateMap _ _ O' (dualBaseChange O' G).hom (bcChar O' χ) = bcTate O' χ :=
  TateOver.ext (funext fun n => Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun φ => by
    change CartierDual.baseChange O O' (G.A n) (1 ⊗ₜ φ) (1 ⊗ₜ charElem χ n) = 1 * algebraMap O O' (χ.pt n φ)
    rw [CartierDual.baseChange_tmul_tmul, apply_charElem, one_mul, one_mul, Algebra.algebraMap_eq_smul_one]))
end GlobalTheory.PerfdLat
