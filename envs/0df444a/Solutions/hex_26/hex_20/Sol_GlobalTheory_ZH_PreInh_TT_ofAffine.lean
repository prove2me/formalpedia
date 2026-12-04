-- Prove2me | solution 1 for GlobalTheory.ZH.PreInh.TT_ofAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:44.719962+00:00
-- url     : https://prove2.me/submissions/e539b578-d255-406e-a034-2cf9863dc9d8

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
import Theorems.hex_37.hex_31.Thm_GlobalTheory_ZH_PreInh_perp_top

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreInh
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.ZH.PreInh
theorem _root_.solution (S : ThetaSys o Ω) [Algebra.FiniteType o S.R] [IsFractionRing S.R Ω]
    (hu : ∀ x, S.th x ≠ 0 → (S.th x)⁻¹ ∈ S.R) (z : (RatModel.ofAffine o Ω S.R).Z) :
    S.TT (RatModel.ofAffine o Ω S.R) z = ⊥ := by
  have h : S.supI (RatModel.ofAffine o Ω S.R) z = {x | S.th x ≠ 0} := by
    refine Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, fun j => ?_⟩⟩
    refine (RatModel.mem_O_ofAffine (A := S.R) (z := z)).2
      ⟨⟨S.th j * (S.th x)⁻¹, S.R.mul_mem (S.th_mem j) (hu x hx)⟩, 1,
        (Ideal.ne_top_iff_one _).1 (PrimeSpectrum.isPrime z).ne_top, ?_⟩
    rw [map_one, div_one, div_eq_mul_inv]
    rfl
  unfold ThetaSys.TT ThetaSys.HH
  rw [h, S.supp, perp_top]
end GlobalTheory.ZH.PreInh
