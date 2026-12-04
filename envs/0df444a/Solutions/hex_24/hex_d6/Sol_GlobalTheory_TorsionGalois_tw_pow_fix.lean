-- Prove2me | solution 1 for GlobalTheory.TorsionGalois.tw_pow_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:23.020091+00:00
-- url     : https://prove2.me/submissions/22bb1b5f-9346-48e3-9479-475280ca9dbd

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_db.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValuesStatement
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_a1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPointsPolarisedAbelianVarietyGalois
import Theorems.hex_e1.hex_86.Thm_GlobalTheory_TorsionGalois_pow_fix
import Theorems.hex_5d.hex_bb.Thm_GlobalTheory_TorsionGalois_tw_one
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_TorsionGalois_tw_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open GlobalTheory.SS
open GlobalTheory GlobalTheory.TorsionGalois
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
namespace GlobalTheory.TorsionGalois
theorem _root_.solution (P : Out.PolAV (Sp K)) (l : ℕ) (τ : Ω ≃ₐ[K] Ω)
    (h : ∀ x : Over.mk (spMap (algebraMap K Ω)) ⟶ P.A, x ^ l = 1 → tw τ ≫ x = x) (n : ℕ)
    (x : Over.mk (spMap (algebraMap K Ω)) ⟶ P.A) (hx : x ^ l ^ n = 1) : tw (τ ^ l ^ n) ≫ x = x := by
  have := P.isAb.comm
  let f : Monoid.End (Over.mk (spMap (algebraMap K Ω)) ⟶ P.A) :=
    MonoidHom.mk' (fun x => tw τ ≫ x) (fun a b => MonObj.comp_mul _ _ _)
  have hf : ∀ (k : ℕ) x, (f ^ k) x = tw (τ ^ k) ≫ x := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, tw_one, Category.id_comp]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, tw_mul, Category.assoc, ← ih]; rfl
  rw [← hf]
  exact pow_fix l f h n x hx
end GlobalTheory.TorsionGalois
