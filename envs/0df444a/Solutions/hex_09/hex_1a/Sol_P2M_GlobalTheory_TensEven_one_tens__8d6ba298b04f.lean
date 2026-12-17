-- Prove2me | solution 1 for P2M_GlobalTheory_TensEven_one_tens__8d6ba298b04f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:51.241973+00:00
-- url     : https://prove2.me/submissions/5992ee2f-937a-40ee-b841-30d392786205

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEven

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensEven
open TopologicalSpace
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
namespace GlobalTheory.TensEven
theorem _root_.solution (T : Tens D D' W) (k : (Fin r × Fin r) × Fin 4) : eSec D'.P.A ≫ tensφ T.pr k = eSec D.P.A := by
  have h1 : (η[D.P.A] : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ D.P.A) = 1 := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have h : ∀ f : D'.P.A ⟶ D.P.A, η[D'.P.A] ≫ f = 1 → eSec D'.P.A ≫ f.left = eSec D.P.A := fun f hf => by
    show η[D'.P.A].left ≫ f.left = η[D.P.A].left
    rw [← Over.comp_left, hf, h1]
  have hi : ∀ i, η[D'.P.A] ≫ T.pr i = 1 := fun i => by
    have := T.pr_hom i
    rw [IsMonHom.one_hom, h1]
  obtain ⟨⟨i, j⟩, m⟩ := k
  fin_cases m
  · exact h (T.pr i * T.pr j) (by rw [MonObj.comp_mul, hi, hi, _root_.mul_one])
  · exact h _ (hi i)
  · exact h _ (hi j)
  · exact h (1 : D'.P.A ⟶ D.P.A) (MonObj.comp_one _)
end GlobalTheory.TensEven
