-- Prove2me | solution 1 for GlobalTheory.ThetaSplit.exists_gen_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:05:44.21805+00:00
-- url     : https://prove2.me/submissions/6bbf123c-aad1-4826-bd6b-e77cfeae92f8

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Theorems.hex_12.hex_44.Thm_GlobalTheory_CommutatorPairing_prod_theta
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ThetaSplit
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.ThetaSplit
theorem _root_.solution {L : LB A.left} (hL : L.IsLB) {m : ℤ} (θ : Out.ThetaGrp A L m (𝟙_ (Over S)))
    {c : 𝟙_ (Over S) ⟶ A} (hθ : θ.pt = c) :
    ∃ v : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 A.left, transl c] ![m, -m]), v.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ A.left) (z : Z) (J), Good L z J →
        val v r z J = CommPairing.tval θ (r ≫ (lift (toUnit A) (𝟙 A)).left) z J := by
  subst hθ
  obtain ⟨v, hv, e⟩ := exists_gen hL (K' := Fin 2) (φ' := ![𝟙 A.left, transl θ.pt]) (ε' := ![m, -m])
    (fun U _ h => (CommutatorPairing.prod_theta θ.pt (toUnit A) (𝟙 A) h).trans (by rw [Fin.prod_univ_two]; rfl))
    (LB.pullGen L (K := Fin 2) ![(snd _ A).left, (Out.translPt A θ.pt).left] ![m, -m] θ.φ
      (lift (toUnit A) (𝟙 A)).left) (DVR.pullGen_isGen _ _ _ _ θ.isGen _)
  exact ⟨v, hv, fun Z r z J hJ => (e Z r z J hJ).trans (val_pull hJ _ _ _)⟩
end GlobalTheory.ThetaSplit
